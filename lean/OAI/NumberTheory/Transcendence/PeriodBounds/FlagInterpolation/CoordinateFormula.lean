module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagConstruction
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.GridCost
import OAI.NumberTheory.Transcendence.CurvePeriods.Key

/-!
# Moving-coordinate display

An API for the flag recipes. Uses FlagInterpolation.Jack, Tilt, Sun etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand Set

variable {Ω I : Type} [fin : Fintype I] [dec : DecidableEq I]

section

variable {u : Ultrafilter Ω} {K : LogScale u} {w : I → ℤ}

omit [Fintype I] in
lemma real_gauge (u : Ultrafilter Ω) (d : Ω → I → ℝ) :
    (gauge u d).map (germConj u) = gauge u d := by
  rw [gauge, ← matrix_germConj]
  congr 1
  ext
  simp [scaleD, diagonal_apply, apply_ite (starRingEnd ℂ)]

omit [Fintype I] in
lemma real_tilt (K : LogScale u) (w : I → ℤ) :
    (tilt K w).map (germConj u) = tilt K w := by
  rw [← gauge_factor, real_gauge]

lemma matUnit {R : Type*} [Field R] {A : Matrix I I R} (h : IsUnit A) : IsUnit A⁻¹ :=
  isUnit_iff_exists_inv.mpr ⟨_,matL h⟩

lemma clear_ratio {d c : Ω → I → ℝ} (hd : ComparableFrames K w d) (hc : ComparableFrames K w c) :
    Clear K ((gauge u d)⁻¹ * gauge u c) where
  unit := (matUnit hd.unit).mul hc.unit
  small := hd.ratio hc
  rev := by
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hd.unit)]
    exact hc.ratio hd

end

namespace Station

variable [Digit] [Stove] {B : Batch Ω} [B.VanishingBatch] {t : Therm}
  {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ} {ξ : Splits}

local notation "Tape'" => Tape (UltraGerm B.U ℂ) I

omit [B.VanishingBatch] in
lemma bonfire_wire (S : Station B t) (ξ) (X : Pack B.U I) :
    (S.assignedFlags ξ).state X =
      (S.flame ξ (fun r => push (tilt S.K X.wt)⁻¹ (X.flag r))).wire
        (fun ω => realD (S.K.height ω) X.wt) := by
  rw [Subsingleton.elim dec (Classical.typeDecidableEq I),
    Subsingleton.elim fin (Fintype.ofFinite I)]
  rfl

def spun (S : Station B t) (X : Pack B.U I) (r : Fin 3) : Tape' :=
  push (tilt S.K X.wt)⁻¹ (X.flag r)

lemma state_eq (S : Station B t) (ξ) (X : Pack B.U I) :
    (S.assignedFlags ξ).state X = actByGerm (tilt S.K X.wt) (S.flame ξ (S.spun X)) := by
  rw [bonfire_wire]
  exact (jack_flicker (tilt_unit S.K X.wt) _).symm

variable {F : Fin 3 → Tape (UltraGerm B.U ℂ) I} {g : Matrix I I (UltraGerm B.U ℂ)}
  {X Y : Pack B.U I}

omit [B.VanishingBatch] [Stove] in
lemma spun_fits (hx : X.Valid S.N) (i) : Fits S.N (S.spun X i) :=
  (hx i).push (matUnit (tilt_unit ..))

namespace Ready

variable (h : S.Ready P σ)
include h

lemma jack_slot (c : Clear S.K g) (j) :
    actByGerm g (S.slot I ξ j) = S.slot I ξ j := by
  fin_cases j <;> simp [slot, h.jack_bulb c, h.jack_veil c, (actByGerm g).map_inf]

lemma jack_flash (hf : ∀ i, Fits S.N (F i)) (c : Clear S.K g) :
    actByGerm g (S.flash ξ F) = S.flash ξ (fun i => push g (F i)) := by
  simp only [flash, combine, (actByGerm g).map_inf, (actByGerm g).map_sup, h.jack_slot c,
    h.face_push _ (hf _) c]

lemma jack_flame (hf : ∀ i, Fits S.N (F i))
    (c : Clear S.K g) (r : g.map (germConj B.U) = g) :
    actByGerm g (S.flame ξ F) = S.flame ξ (fun i => push g (F i)) := by
  rw [flame, (actByGerm g).map_sup, flame, ← h.jack_flash hf c, conj_jack c.unit, r]

lemma round_jack {d} (hd : ComparableFrames S.K X.wt d) (hx : X.Valid S.N) :
    (S.assignedFlags ξ).state X = actByGerm (gauge B.U d) (S.flame ξ (moved d X)) := by
  have u := tilt_unit S.K X.wt
  have c : Clear S.K ((gauge B.U d)⁻¹ * tilt S.K X.wt) :=
    clear_ratio hd (ComparableFrames.unrounded ..)
  refine (actByGerm (gauge B.U d)⁻¹).injective ?_
  rw [state_eq, ← jack_mul (matUnit hd.unit) u, h.jack_flame (spun_fits hx) c, jackL hd.unit]
  · simp only [spun, push_mul, push_right u]
    rfl
  · rw [Matrix.map_mul, CurvePeriods.map_matrix_inv, real_gauge, real_tilt]

lemma round_wire {d} (hd : ComparableFrames S.K X.wt d) (hx : X.Valid S.N) :
    (S.assignedFlags ξ).state X = (S.flame ξ (moved d X)).wire (fun ω => scaleD (d ω)) :=
  (h.round_jack hd hx).trans (jack_flicker hd.unit _)

lemma change_map (hx : X.Valid S.N)
    (u : IsUnit g) (r : g.map (germConj B.U) = g)
    (f : ∀ i, push g (X.flag i) = Y.flag i)
    (sm : S.K.log.All .sub (turn S.K X.wt Y.wt g))
    (rev : S.K.log.All .sub (turn S.K Y.wt X.wt g⁻¹)) :
    actByGerm g ((S.assignedFlags ξ).state X) = (S.assignedFlags ξ).state Y := by
  have v := tilt_unit S.K X.wt
  have w := tilt_unit S.K Y.wt
  have c : Clear S.K ((tilt S.K Y.wt)⁻¹ * g * tilt S.K X.wt) :=
    ⟨((matUnit w).mul u).mul v, sm, by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (tilt_det ..),
        ← Matrix.mul_assoc]
      exact rev⟩
  refine (actByGerm (tilt S.K Y.wt)⁻¹).injective ?_
  rw [state_eq, state_eq, jackL w, ← jack_mul (matUnit w) u,
    ← jack_mul ((matUnit w).mul u) v, h.jack_flame (spun_fits hx) c]
  · simp only [spun, push_mul, push_right v, f]
    rfl
  · rw [Matrix.map_mul, Matrix.map_mul, CurvePeriods.map_matrix_inv, real_tilt, real_tilt, r]

lemma flash_in (hf : ∀ i, Fits S.N (F i)) : S.Inside (S.flash ξ F) :=
  h.combine_in _ fun i => (h.bright_face .plus (hf i)).toInside

lemma flash_pole (hf : ∀ i, Fits S.N (F i)) :
    S.flash ξ F ∈ Icc (S.bottom I) (S.pole I .plus) := by
  have p (i) : S.face .plus (F i) ⊓ S.slot I ξ i ≤ S.pole I .plus :=
    inf_le_left.trans (h.face_on .plus (hf i)).2
  exact ⟨(h.flash_in hf).lo,sup_le (sup_le (p 0) (p 1)) (p 2)⟩

section
omit dec

lemma pole_mirror {x : ComplexBand B t I}
    (p : x ∈ Icc (S.bottom I) (S.pole I .plus)) :
    x.conj ∈ Icc (S.bottom I) (S.pole I .minus) :=
  ⟨(h.conj_bottom.symm.trans_le (conj_le_conj.mpr p.1)),
    (conj_le_conj.mpr p.2).trans_eq (h.conj_pole .plus)⟩

lemma reach_mirror {x : ComplexBand B t I} (p : x ∈ Icc (S.bottom I) (S.pole I .plus)) :
    S.reachHt (x ⊔ x.conj) = 2 * S.reachHt x := by
  rw [prism_reach h.shard p (h.pole_mirror p), two_mul, reachHt, reachHt, length_conj]

lemma inside_mirror {x : ComplexBand B t I} (hx : S.Inside x) : S.Inside x.conj where
  mx := hx.mx.conj
  lo := by rw [← h.conj_bottom, conj_le_conj]; exact hx.lo
  hi := by rw [← h.conj_top, conj_le_conj]; exact hx.hi

end

lemma flame_in (hf : ∀ i, Fits S.N (F i)) : S.Inside (S.flame ξ F) :=
  let v := h.flash_in (ξ := ξ) hf
  v.sup (h.inside_mirror v)

variable [StateSpace.DialLaw] (q : Generic S.K S.N S.W ξ)
include q

lemma flash_head (hf : ∀ i, Fits S.N (F i)) (e : F 1 = F 0) :
    S.flash ξ F =
      S.face .plus (F 0) ⊓ S.bulb I ξ.a ⊔ S.face .plus (F 2) ⊓ S.veil I ξ.a := by
  rw [flash, combine, e, h.red_red q (h.bright_face .plus (hf 0)).toInside]
  rfl

lemma flash_tail (hf : ∀ i, Fits S.N (F i)) (e : F 1 = F 2) :
    S.flash ξ F =
      S.face .plus (F 0) ⊓ S.bulb I ξ.s ⊔ S.face .plus (F 2) ⊓ S.veil I ξ.s := by
  rw [flash, combine, e, sup_assoc, h.blue_blue q (h.bright_face .plus (hf 2)).toInside]
  rfl

lemma flash_two {f g : Tape'} (hf : Fits S.N f) (hg : Fits S.N g) :
    S.flash ξ ![f,g,g] = S.face .plus f ⊓ S.bulb I ξ.s ⊔ S.face .plus g ⊓ S.veil I ξ.s :=
  h.flash_tail q (by intro i; fin_cases i; exact hf; exact hg; exact hg) rfl

lemma flash_one {f : Tape'} (hf : Fits S.N f) :
    S.flash ξ (fun _ => f) = S.face .plus f :=
  (h.mosaic q).uniform (h.bright_face .plus hf).toInside

lemma tail (hx : X.Valid S.N) {ζ} (q' : Generic S.K S.N S.W ζ)
    (he : X.flag 1 = X.flag 2) (le : ξ.s = ζ.s) :
    (S.assignedFlags ξ).state X = (S.assignedFlags ζ).state X := by
  have e : S.spun X 1 = S.spun X 2 := by unfold spun; rw [he]
  rw [state_eq, state_eq, flame, flame, h.flash_tail q (spun_fits hx) e,
    h.flash_tail q' (spun_fits hx) e, le]

lemma head (hx : X.Valid S.N) {ζ} (q' : Generic S.K S.N S.W ζ)
    (he : X.flag 1 = X.flag 0) (le : ξ.a = ζ.s) :
    (S.assignedFlags ξ).state X = (S.assignedFlags ζ).state (.two X.wt (X.flag 0) (X.flag 2)) := by
  have e : S.spun X 1 = S.spun X 0 := by unfold spun; rw [he]
  have two : S.spun (.two X.wt (X.flag 0) (X.flag 2)) =
      ![S.spun X 0,S.spun X 2,S.spun X 2] := by
    funext i
    fin_cases i <;> rfl
  rw [state_eq, state_eq, flame, flame, h.flash_head q (spun_fits hx) e, le, two,
    h.flash_two q' (spun_fits hx 0) (spun_fits hx 2)]
  rfl

lemma one_face {w} {f : Tape'} (hf : Fits S.N f) :
    (S.assignedFlags ξ).state (.one w f) =
      let x := actByGerm (tilt S.K w) (S.face .plus (push (tilt S.K w)⁻¹ f))
      x ⊔ x.conj := by
  rw [state_eq]
  change actByGerm (tilt S.K w) (S.flame ξ fun _ => push (tilt S.K w)⁻¹ f) = _
  dsimp only
  rw [flame, h.flash_one q (hf.push (matUnit (tilt_unit ..))), (actByGerm (tilt S.K w)).map_sup,
    conj_jack (tilt_unit ..), real_tilt]

omit q [StateSpace.DialLaw] in
lemma poised_face {w} {f : Tape'} {d} (hf : Fits S.N f) (a : Shows f d g)
    (c : Clear S.K ((tilt S.K w)⁻¹ * g)) :
    actByGerm (tilt S.K w) (S.face .plus (push (tilt S.K w)⁻¹ f)) = actByGerm g (S.rim .plus d) := by
  have u := tilt_unit S.K w
  rw [h.read _ (hf.push (matUnit u)) (a.push (matUnit u)) c,
    jack_mul (matUnit u) a.unit, jackR u]

omit h q [StateSpace.DialLaw] [B.VanishingBatch] [Stove] in
lemma poised_clear {w} (p : ControlledFrame S.K w g) :
    Clear S.K ((tilt S.K w)⁻¹ * g) :=
  ⟨(matUnit (tilt_unit ..)).mul p.unit, p.small, by
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (tilt_det ..)]
    exact p.inv⟩

lemma align_aux {w} {f : Tape'} {d e} (hf : Fits S.N f)
    (a : Shows f d g) (b : Shows f e (g.map (germConj B.U))) (p : ControlledFrame S.K w g) :
    (S.assignedFlags ξ).state (.one w f) = actByGerm g (lineup S.W d e) := by
  have hd := a.fits_iff.mp hf
  have he := b.fits_iff.mp hf
  have c := poised_clear p
  have d' := c.bar
  rw [Matrix.map_mul, CurvePeriods.map_matrix_inv, real_tilt] at d'
  rw [h.one_face q hf]
  dsimp only
  rw [h.lineup_join hd he, (actByGerm g).map_sup]
  refine congrArg₂ (· ⊔ ·) (h.poised_face hf a c) ?_
  rw [h.poised_face hf b d', conj_jack b.unit, h.conj_rim .plus he]
  have : (g.map (germConj B.U)).map (germConj B.U) = g := by
    ext; exact germConj_involutive _
  rw [this]
  rfl

omit fin dec in
lemma images : (S.assignedFlags ξ).Images S.K S.N S.W where
  wash A hf a p := by
    rw [h.one_face q hf]
    dsimp only
    rw [h.poised_face hf a (poised_clear p), jack_flicker a.unit]
    rfl
  align A hf a b p :=
    (h.align_aux q hf a b p).trans (jack_flicker a.unit _)

end Ready
end Station
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
