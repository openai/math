module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.Robust
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandProducts
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.NormalizedStates
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.SquaredDistance

/-!
# StateSpace full-band calculus

*Arithmetic estimates* §E8 proof; see `FullBand.Core`. Uses the robustness statements
(`FullBand.Proxy`), LimitStates order theory, pad laws. Credits as in these files.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates
open scoped Alphabet

namespace FullBand.Perform

section
variable [Digit] [StateLaws] [Robust] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
variable {I J : Type} [Finite I] [Finite J] {x y : BandFamily B t I}

omit [Robust] in
lemma max_live (loc : x.Localized) (h : x.RMaxwell) : x.Live := by
  classical
  let := Fintype.ofFinite I
  have hd : x.D x = 0 :=
    (B.eval_congr ((Eventually.and loc h).mono fun _ hi => StateSpace.RMaxwell_D_self hi.2 hi.1)).trans (B.eval_const _)
  refine ⟨loc, hd, Eq.trans ?_ hd⟩
  unfold BandFamily.D BandFamily.Dshift BandFamily.sign BandFamily.act
  exact B.eval_congr <| Eventually.mono h fun i hi => congrArg (fun z => (StateSpace.Ds 0 z (x i)).toReal) (StateSpace.RMaxwell_neg hi)

omit [Robust] in
lemma inhabited : ∃ x : BandFamily B t I, x.Live := by
  let f : I → BandFamily B t Unit := fun _ i => StateSpace.marker (B.arena i) _
  exact ⟨BandFamily.family f,
    max_live (Eventually.of_forall fun _ =>
      StateSpace.localized_reindex (StateSpace.localized_pile fun _ => StateSpace.localized_marker) _)
      (BandFamily.RMaxwell.family fun _ => Eventually.of_forall fun _ => StateSpace.rmaxwell_marker)⟩

lemma canonical (a : FullBand B t I) : a.rep.Shows a := shows_of _ inhabited

lemma sim (a : FullBand B t I) (u) : a.rep.Proxy (a.rep.fullIn u) :=
  (canonical a).live.localized.proxy u

lemma below (a : FullBand B t I) (u) : (a.rep.fullIn u).Shows (a.fullIn u) :=
  ((sim a u).live.mpr (canonical a).live).shows

lemma D (a b : FullBand B t I) (u) :
    (a.fullIn u).D (b.fullIn u) = B.belowIn u (a.D b) :=
  ((below a u).D_eq (below b u)).symm.trans ((sim a u).D (sim b u))

lemma Dshift (a b : FullBand B t I) (u) {s} (hs : 0 ≤ s) :
    ((a.fullIn u).shift (-s)).D (b.fullIn u) = B.belowIn u (a.Dshift s b) :=
  (((below a u).shift _).D_eq (below b u)).symm.trans ((sim a u).Dshift (sim b u) hs)

lemma sq (a b : FullBand B t I) (u) :
    (a.fullIn u).sq (b.fullIn u) = B.belowIn u (a.sq b) :=
  ((below a u).sq_eq (below b u)).symm.trans ((sim a u).sq (sim b u))

variable {a b : FullBand B t I}

lemma le_iff : a ≤ b ↔ a.D b = 0 := by
  rw [← full_le_full, ← fullIn_default, ← fullIn_default, Obj.le_def, D, B.belowIn_zero]

omit [StateLaws] in
lemma le (hx : x.Shows a) (hy : y.Shows b) : a ≤ b ↔ x.D y = 0 := by
  have showFull {x : BandFamily B t I} {a} (h : x.Shows a) : x.full.Shows a.full :=
    ⟨(h.live.localized.proxy default).live.mpr h.live, h.obj_full⟩
  rw [← full_le_full, (showFull hx).le_iff (showFull hy)]
  rw [show x.full.D y.full = B.belowIn default (x.D y) from
    (hx.live.localized.proxy default).D (hy.live.localized.proxy default), B.belowIn_zero]

lemma showFull (hx : x.Shows a) (u) : (x.fullIn u).Shows (a.fullIn u) := by
  have p := hx.live.localized.proxy u
  apply (below a u).congr (p.live.mpr hx.live)
  exact ⟨by rw [p.D (sim a u), B.belowIn_zero, ← le hx (canonical a)],
    by rw [(sim a u).D p, B.belowIn_zero, ← le (canonical a) hx]⟩

lemma showLength (hx : x.Shows a) : x.length = a.length := by
  apply sub_eq_zero.mp
  apply (B.belowIn_zero default).mp
  unfold FullBand.length
  rw [← (hx.live.localized.proxy default).length (sim a default), (showFull hx _).length_eq,
    (below a _).length_eq, sub_self]

lemma showDshift (hx : x.Shows a) (hy : y.Shows b) {s} (hs : 0 ≤ s) :
    x.Dshift s y = a.Dshift s b := by
  rw [← B.belowIn_eq default, ← Dshift a b _ hs, ← ((showFull hx _).shift _).D_eq (showFull hy _)]
  exact ((hx.live.localized.proxy _).Dshift (hy.live.localized.proxy _) hs).symm

lemma showSq (hx : x.Shows a) (hy : y.Shows b) : x.sq y = a.sq b := by
  rw [← B.belowIn_eq default, ← sq, ← (showFull hx _).sq_eq (showFull hy _)]
  exact ((hx.live.localized.proxy _).sq (hy.live.localized.proxy _)).symm

structure Match (x : BandFamily B t I) (u) (c : Obj (B.deepIn u) (FullLabels I)) : Prop where
  live : x.Live
  eq : x.obj.fullIn u = c

lemma certify {u} {p : Raw (B.deepIn u) (FullLabels I)} (prox : x.Proxy p) {c}
    (h : p.Shows c) : Match x u c :=
  let l := prox.live.mp h.live
  ⟨l, (showFull l.shows u).unique (prox.shows_iff.mp h) rfl⟩

omit [StateLaws] [B.VanishingBatch] in
lemma Match.shows {c} (hx : Match x default c) (hy : Match y default c) :
    x.Shows y.obj :=
  ⟨hx.live, full_injective <| by rw [← fullIn_default, ← fullIn_default, hx.eq, hy.eq]⟩

lemma low (hx : x.Shows a) (hy : y.Shows b) (u) :
    Match (x.lowOut y) u (a.fullIn u ⊓ b.fullIn u) :=
  certify ((hx.live.localized.proxy u).lowOut (hy.live.localized.proxy u))
    ((showFull hx u).inf (showFull hy u))

lemma high (hx : x.Shows a) (hy : y.Shows b) (u) :
    Match (x.highOut y) u (a.fullIn u ⊔ b.fullIn u) :=
  certify ((hx.live.localized.proxy u).highOut (hy.live.localized.proxy u))
    ((showFull hx u).sup (showFull hy u))

lemma shift (hx : x.Shows a) (s u) :
    Match (x.shift s) u ((a.fullIn u).shift s) :=
  certify ((hx.live.localized.proxy u).shift s) ((showFull hx u).shift s)

lemma sliceLow (hx : x.Shows a) (s u) :
    Match (x.sliceLow s) u (a.fullIn u ⊓ Obj.anchor _ _ s) :=
  certify ((hx.live.localized.proxy u).sliceLow s) ((showFull hx u).inf (Raw.shows_anchor ..))

lemma gradeQ {x : BandFamily B t (I ⊕ J)} {a} (hx : x.Shows a) (u) :
    Match x.gradeQ u ((a.fullIn u).gradeQ fun p => (fullDivision I J p).toEquiv) :=
  certify (hx.live.localized.proxy u).gradeQ ((showFull hx u).gradeQ fun _ => .of_addEquiv _)

lemma sliceHigh (hx : x.Shows a) (s u) :
    Match (x.sliceHigh s) u (a.fullIn u ⊔ Obj.anchor _ _ s) :=
  certify ((hx.live.localized.proxy u).sliceHigh s) ((showFull hx u).sup (Raw.shows_anchor ..))

lemma gradeK {x : BandFamily B t (I ⊕ J)} {a} (hx : x.Shows a) (u) :
    Match x.gradeK u ((a.fullIn u).gradeK fun p => (fullDivision I J p).toEquiv) :=
  certify (hx.live.localized.proxy u).gradeK ((showFull hx u).gradeK fun _ => .of_addEquiv _)

lemma tensor {y : BandFamily B t J} {b} (hx : x.Shows a) (hy : y.Shows b) (u) :
    Match (x.tensor y) u (((a.fullIn u).pack (b.fullIn u)).relabel
      fun p => (fullDivision I J p).toEquiv.symm) :=
  certify ((hx.live.localized.proxy u).tensor (hy.live.localized.proxy u))
    (((showFull hx u).pack (showFull hy u)).run fun p => (fullDivision I J p).symm)

lemma reindex (hx : x.Shows a) (e : I ≃ J) (u) :
    Match (x.reindex e) u ((a.fullIn u).relabel fun p => (fullRelabel e p).toEquiv) :=
  certify ((hx.live.localized.proxy u).reindex e) ((showFull hx u).run _)

lemma pile {f : J → BandFamily B t I} {a : J → FullBand B t I} (hf : ∀ j, (f j).Shows (a j)) (u) :
    Match (BandFamily.pile f) u ((Obj.packPi fun j => (a j).fullIn u).relabel
      fun i => (fullRows J I i).symm.toEquiv) := by
  have loc : (BandFamily.pile f).Localized :=
    (eventually_all.mpr fun j => (hf j).live.localized).mono fun _ h => StateSpace.localized_pile h
  refine certify (loc.proxy u)
    (((Raw.Shows.packPi fun j => showFull (hf j) u).run fun i => (fullRows J I i).symm).congr_eventually ?_)
  exact Eventually.of_forall fun i => (StateSpace.restrict_pile (fun j => f j i.1) (radial i.2)).symm

variable (K : α → DigitBand I)

omit [Robust] in
lemma bound (hx : x.Localized) (hy : y.Localized) :
    (x.restrict K).D (y.restrict K) ≤ x.D y := by
  apply B.eval_mono
  filter_upwards [hx,hy] with i hi gi
  have h := (ENNReal.ofReal_le_iff_le_toReal (StateSpace.Ds_lt_top le_rfl hi gi).ne).mp
    (StateSpace.D_restrict_le 0 (x i) (y i) (K i))
  rw [neg_zero,Arena.shift_zero] at h
  exact h

omit [Robust] in
lemma caps (x : BandFamily B t I) : (x.restrict K).Caps t.l t.u :=
  Eventually.of_forall fun _ => StateSpace.caps_restrict _ _

lemma zero (hx : x.Localized) (hy : y.Localized) (e : x.D y = 0) :
    (x.restrict K).D (y.restrict K) = 0 :=
  le_antisymm ((bound K hx hy).trans_eq e) (Raw.D_nonneg _ _)

lemma lives (hx : x.Live) : (x.restrict K).Live := by
  classical
  let := Fintype.ofFinite I
  refine ⟨⟨_,_,caps K x⟩, zero K hx.localized hx.localized hx.self, ?_⟩
  have loc : x.sign.Localized :=
    Eventually.mono hx.localized fun _ hi => StateSpace.localized_act hi (by simp [Matrix.det_neg])
  refine Eq.trans ?_ (zero K loc hx.localized hx.sign)
  unfold BandFamily.sign BandFamily.act BandFamily.restrict
  exact B.eval_congr (Eventually.of_forall fun i => by
    dsimp only
    rw [StateSpace.restrict_neg_one]
    exact (Verify.neg_defect ..).symm)

lemma restrict (a : FullBand B t I) : (a.rep.restrict K).Shows (a.restrict K) :=
  (lives K (canonical a).live).shows

lemma showRestrict (hx : x.Shows a) : (x.restrict K).Shows (a.restrict K) :=
  (restrict K a).congr (lives K hx.live)
    ⟨zero K hx.live.localized (canonical a).live.localized ((le hx (canonical a)).mp le_rfl),
     zero K (canonical a).live.localized hx.live.localized ((le (canonical a) hx).mp le_rfl)⟩

theorem convention : Convention B t I where
  exists_live := inhabited
  le_iff := le_iff
  live_iff x u :=
    ⟨fun l => ⟨l.localized, (l.localized.proxy u).live.mpr l⟩,
     fun h => (h.1.proxy u).live.mp h.2⟩
  maxwell_live := max_live
  cmaxwell_live l h := max_live l h.real
  band_restrict a K := (restrict K a).band (caps K _)
  restrict_D_le a b K := by
    rw [← (restrict K a).D_eq (restrict K b)]
    exact bound K (canonical a).live.localized (canonical b).live.localized
  restrict_sq_le a b K := by
    rw [← (restrict K a).sq_eq (restrict K b)]
    exact B.eval_mono <| Eventually.of_forall fun i =>
      pow_le_pow_left₀ dist_nonneg ((StateSpace.lipschitz_restrict (K i)).dist_le_mul .. |>.trans_eq (one_mul _)) _
  fullIn_band a u := (below a u).band (sim a u).caps
  fullIn_D := D
  fullIn_Dshift := Dshift
  fullIn_sq := sq
  fullIn_length_sub a b u := by
    rw [← (below a u).length_eq, ← (below b u).length_eq]
    exact (sim a u).length (sim b u)
  fullIn_inf a b u := (low (canonical a) (canonical b) u).eq
  fullIn_sup a b u := (high (canonical a) (canonical b) u).eq
  fullIn_shift a s u := (shift (canonical a) s u).eq
  fullIn_sliceLow a s u := (sliceLow (canonical a) s u).eq
  fullIn_sliceHigh a s u := (sliceHigh (canonical a) s u).eq
  fullIn_gradeQ a u := (gradeQ (canonical a) u).eq
  fullIn_gradeK a u := (gradeK (canonical a) u).eq
  fullIn_tensor a b u := (tensor (canonical a) (canonical b) u).eq
  fullIn_reindex a s u := (reindex (canonical a) s u).eq

lemma unique (hx : x.Shows a) (hy : y.Shows b)
    (eq : ∀ᶠ i in B.U, x i = y i) : a = b := by
  apply full_injective
  rw [← fullIn_default, ← fullIn_default]
  refine ((showFull hx default).congr_eventually ?_).unique (showFull hy default) rfl
  exact (Inner.eventually_both ..).mpr (eq.mono fun i h => Eventually.of_forall fun n =>
    congrArg (StateSpace.restrict (radial n)) h)

section
variable [Fintype I] [DecidableEq I]
variable {g : α → Matrix I I ℝ}

omit [Finite I] [Digit] [Robust] [StateLaws] in
lemma det {m : Matrix I I ℝ} (h : IsUnit m) : m.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero

omit [Robust] [StateLaws] [B.VanishingBatch] [Fintype I] in
lemma sign_eq (x : BandFamily B t I) : x.sign = x.act (fun _ => -1) := by
  cases Subsingleton.elim (inferInstance : DecidableEq I) (Classical.typeDecidableEq I)
  rfl

omit [Robust] in
lemma preserves (hg : ∀ᶠ i in B.U, IsUnit (g i)) {s} (hs : 0 ≤ s) :
    (x.act g).Dshift s (y.act g) = x.Dshift s y :=
  B.eval_congr <| hg.mono fun _ h => congrArg _ (StateSpace.Ds_act hs (det h) ..)

omit [Robust] in
lemma preservesD (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.act g).D (y.act g) = x.D y :=
  preserves hg le_rfl

omit [Robust] in
lemma acts (hx : x.Live) (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.act g).Live := by
  refine ⟨(hg.and hx.localized).mono (fun _ h => StateSpace.localized_act h.2 (det h.1)),
    (preservesD hg).trans hx.self, Eq.trans ?_ ((preservesD hg).trans hx.sign)⟩
  rw [sign_eq, sign_eq]
  unfold BandFamily.D BandFamily.Dshift BandFamily.act
  have hm : (-1 : Matrix I I ℝ).det ≠ 0 := det (isUnit_one.neg)
  exact B.eval_congr <| hg.mono fun i h => by
    dsimp only
    rw [← StateSpace.act_mul hm (det h), ← StateSpace.act_mul (det h) hm, neg_one_mul, mul_neg_one]

lemma actMono (hg : ∀ᶠ i in B.U, IsUnit (g i)) (hx : x.Shows a) (hy : y.Shows b) (h : a ≤ b) :
    (x.act g).obj ≤ (y.act g).obj := by
  rw [le (acts hx.live hg).shows (acts hy.live hg).shows, preservesD hg, ← le hx hy]
  exact h

lemma showAct (hx : x.Shows a) (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.act g).Shows (a.act g) :=
  ⟨acts hx.live hg, le_antisymm (actMono hg hx (canonical a) le_rfl) (actMono hg (canonical a) hx le_rfl)⟩

theorem symmetry : Symmetry B t I where
  Dshift_act hg a b _ hs := by
    rw [← showDshift (showAct (canonical a) hg) (showAct (canonical b) hg) hs]
    exact preserves hg hs
  length_act hg a := by
    rw [← showLength (showAct (canonical a) hg), FullBand.length]
    unfold BandFamily.length
    rw [← B.eval_sub]
    apply B.eval_congr
    filter_upwards [hg, (canonical a).live.localized] with i h k
    simpa [BandFamily.act, Real.norm_eq_abs] using StateSpace.length_act k (det h)
  sq_act hg a b := by
    rw [← showSq (showAct (canonical a) hg) (showAct (canonical b) hg)]
    exact B.eval_congr <| hg.mono fun _ h => congrArg (· ^ 2) ((StateSpace.isometry_act (det h)).dist_eq ..)
  act_one a := unique (showAct (canonical a) (Eventually.of_forall fun _ => isUnit_one)) (canonical a)
    (Eventually.of_forall fun _ => StateSpace.act_one _)
  act_mul hg hh a :=
    unique (showAct (canonical a) ((hg.and hh).mono fun _ h => h.1.mul h.2))
      (showAct (showAct (canonical a) hh) hg)
      ((hg.and hh).mono fun _ h => StateSpace.act_mul (det h.1) (det h.2) _)
end

theorem display : Display B t I where
  length := showLength
  Dshift := showDshift
  sq := showSq
  fullIn := showFull
  restrict hx K := showRestrict K hx
  lowOut hx hy := (low hx hy _).shows (low (canonical _) (canonical _) _)
  highOut hx hy := (high hx hy _).shows (high (canonical _) (canonical _) _)
  shift hx s := (shift hx s _).shows (shift (canonical _) _ _)
  sliceLow hx s := (sliceLow hx s _).shows (sliceLow (canonical _) _ _)
  sliceHigh hx s := (sliceHigh hx s _).shows (sliceHigh (canonical _) _ _)
  act hx _ hg := showAct hx hg
  tensor hx hy := (tensor hx hy _).shows (tensor (canonical _) (canonical _) _)
  gradeQ hx := (gradeQ hx _).shows (gradeQ (canonical _) _)
  gradeK hx := (gradeK hx _).shows (gradeK (canonical _) _)
  reindex hx e := (reindex hx e _).shows (reindex (canonical _) _ _)
  pile hf := (pile hf _).shows (pile (fun _ => canonical _) _)
end

public theorem of_prerequisites : StateLaws → Robust → Core := by
  intro _ _
  exact {
    display := fun _ _ _ _ => display
    convention := fun _ _ _ _ => convention
    symmetry := fun _ _ _ _ => symmetry }

end FullBand.Perform
end OAI.NumberTheory.Transcendence.PeriodBounds
