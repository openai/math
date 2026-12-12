module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close

/-!
# StateSpace proxy rules

For *Arithmetic estimates* §E8. See `FullBand.Proxy`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Filter Topology LimitStates
open scoped Alphabet

namespace FullBand
namespace Verify

open Arena in
-- compare CuspComparison.defect_price for similar use of reading Lipschitz.
public theorem defectLipschitz_holds : Arena.Facts → DefectSensitivity := by
  intro _
  constructor
  intro _ A X Y _ f x x' y y'
  have := A.alphabet x
  have := A.alphabet y
  have h := (lipschitz_entropy Prod.snd).dist_le_mul
    (run (shear f) (x ⊠ y)) (run (shear f) (x' ⊠ y'))
  simp only [entropy_run, shannon_snd, dist_run] at h
  unfold defect
  rw [← Real.dist_eq]
  refine (dist_add_add_le _ _ _ _).trans ((add_le_add h ((A.lipschitz_length Y).dist_le_mul _ _)).trans ?_)
  change √(width Y) * _ + √(width Y) * _ ≤ _
  rw [two_mul, add_mul]
  gcongr
  · exact dist_pack_le ..
  · exact le_add_of_nonneg_left dist_nonneg

open Bond (Decays)
open StateSpace (Reel)

public lemma limit {f : ℕ → ℝ} (h : Decays f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨a, h⟩ := h
  exact squeeze_zero_norm h a.tendsto_fee

public lemma patch {f g : ℕ → ℝ} (hg : Decays g) (h : ∀ᶠ n in atTop, ‖f n‖ ≤ g n) :
    Decays f := by
  obtain ⟨a, hg⟩ := hg
  have b : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖f n‖ / Real.exp (-a.rate * n)) :=
    ⟨a.amp, h.mono fun n hn => (div_le_iff₀ (Real.exp_pos _)).mpr
      ((hn.trans (le_abs_self _)).trans (hg n))⟩
  obtain ⟨C, hC⟩ := b.bddAbove_range
  exact ⟨{ a with amp := max C 0, amp_nn := le_max_right .. }, fun n =>
    (div_le_iff₀ (Real.exp_pos _)).mp ((hC (Set.mem_range_self n)).trans (le_max_left ..))⟩

section

variable [Digit] [StateLaws]
variable {A : Arena} [A.FlagInterpolation] [A.Fold]
variable {t : Therm} {I J : Type} [Finite I] [Finite J]
variable {x y : StateSpace A t I} {p q : Reel A I}

lemma canonical (hx : x.Localized) : x.Proxy x.rho := by
  refine ⟨hx, fun _ => StateSpace.caps_restrict _ _, ?_⟩
  obtain ⟨a,h⟩ := hx
  refine patch (a.decay_fee.const_mul 2) <| (a.ready_eventually 1).mono fun _ hn => ?_
  rw [Real.norm_of_nonneg dist_nonneg]
  exact StateSpace.close_dist h hn le_rfl

lemma approx (hx : x.Proxy p) : Decays fun n => dist (p n) (x.rho n) :=
  hx.decay.mono fun n => by
    have := AmbientSpace.dist_restrict (radial n) (StateSpace.lives x) (AmbientSpace.embed_lives (p n))
    rw [AmbientSpace.restrict_embed] at this
    rw [Real.norm_of_nonneg dist_nonneg, dist_comm]
    exact this

lemma extend (hx : x.Proxy p) (hq : ∀ n, Arena.Caps t.l t.u (q n))
    (h : Decays fun n => dist (q n) (p n)) : x.Proxy q := by
  refine ⟨hx.localized, hq, (hx.decay.add h).mono fun n => ?_⟩
  rw [Real.norm_of_nonneg dist_nonneg]
  refine (dist_triangle _ (AmbientSpace.embed t (p n)) _).trans ?_
  rw [(AmbientSpace.isometry_embed _).dist_eq, dist_comm (p n)]

variable [Arena.Facts]

lemma tensor {y : StateSpace A t J} {q} (hx : x.Proxy p) (hy : y.Proxy q) :
    (x.tensor y).Proxy (fun n => (radial n).stitch (p n) (q n)) := by
  refine ⟨StateSpace.localized_tensor hx.localized hy.localized, fun n => ?_,
    (hx.decay.add hy.decay).mono fun n => ?_⟩
  · exact ((hx.caps n).pack (hy.caps n)).run (radial n).divide.symm
  · erw [Real.norm_of_nonneg dist_nonneg, StateSpace.val_tensor, AmbientSpace.embed_stitch,
      ← sq_le_sq₀ dist_nonneg (by positivity), AmbientSpace.sq_tensor, add_sq]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

lemma reindex (hx : x.Proxy p) (e : I ≃ J) :
    (x.reindex e).Proxy (fun n => run ((radial n).relabel e).toEquiv (p n)) := by
  refine ⟨StateSpace.localized_reindex hx.localized _, fun n => (hx.caps n).run _,
    hx.decay.congr fun n => ?_⟩
  erw [StateSpace.val_reindex, AmbientSpace.embed_relabel, (AmbientSpace.isometry_reindex _).dist_eq]
  rfl

lemma shift (hx : x.Proxy p) (s) :
    (x.shift s).Proxy (fun n => A.shift (p n) s) := by
  have hw : t.width = (t.offset s).width := by simp
  refine extend (canonical (StateSpace.localized_rebase hw hx.localized)) (fun n => (hx.caps n).shift s)
    ((approx hx).congr fun n => ?_)
  unfold StateSpace.rho StateSpace.shift
  rw [StateSpace.restrict_rebase hw]
  simp

lemma gradeQ {x : StateSpace A t (I ⊕ J)} {p} (hx : x.Proxy p) :
    x.gradeQ.Proxy (fun n => Arena.gradeQ (radial n).divide.toEquiv (p n)) := by
  refine ⟨StateSpace.localized_gradeQ hx.localized,
    fun n => (hx.caps n).gradeQ (.of_addEquiv _), hx.decay.mono fun n => ?_⟩
  rw [Real.norm_of_nonneg dist_nonneg, StateSpace.val_gradeQ]
  erw [← AmbientSpace.gradeQ_embed (radial n) (p n),
    ← sq_le_sq₀ dist_nonneg dist_nonneg]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (AmbientSpace.sq_grade _ _)

lemma gradeK {x : StateSpace A t (I ⊕ J)} {p} (hx : x.Proxy p) :
    x.gradeK.Proxy (fun n => Arena.gradeK (radial n).divide.toEquiv (p n)) := by
  refine ⟨StateSpace.localized_gradeK hx.localized,
    fun n => (hx.caps n).gradeK (.of_addEquiv _), hx.decay.mono fun n => ?_⟩
  rw [Real.norm_of_nonneg dist_nonneg, StateSpace.val_gradeK]
  erw [← AmbientSpace.gradeK_embed (radial n) (p n),
    ← sq_le_sq₀ dist_nonneg dist_nonneg]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (AmbientSpace.sq_grade _ _)

-- Use Close.mono directly for relaxation (cf. also SweepEstimates.relax).
lemma outputs (hx : x.Proxy p) (hy : y.Proxy q) :
    (x.lowOut y).Proxy (fun n => Arena.lowOut (p n) (q n)) ∧
    (x.highOut y).Proxy (fun n => Arena.highOut (p n) (q n)) := by
  obtain ⟨a,ha⟩ := hx.localized
  obtain ⟨b,hb⟩ := hy.localized
  obtain ⟨c,h⟩ := StateSpace.out_rate (ι := I) t.width (a+b)
  obtain ⟨hl,hu,h⟩ := h le_rfl (ha.mono (Bond.add_left ..)) (hb.mono (Bond.add_right ..))
  have hd := c.decay_fee.add ((approx hx).add (approx hy))
  constructor
  · refine ⟨⟨_, hl⟩, fun n => ?_, patch hd ((c.ready_eventually 1).mono fun n hn => ?_)⟩
    · simpa using (hx.caps n).lowOut (hy.caps n)
    rw [Real.norm_of_nonneg dist_nonneg]
    refine (dist_triangle _ _ _).trans (add_le_add (h hn le_rfl).1 ?_)
    rw [(AmbientSpace.isometry_embed _).dist_eq, dist_comm]
    exact (Arena.dist_gradeQ ..).trans (dist_pack_le ..)
  · refine ⟨⟨_, hu⟩, fun n => ?_, patch hd ((c.ready_eventually 1).mono fun n hn => ?_)⟩
    · simpa using (hx.caps n).highOut (hy.caps n)
    rw [Real.norm_of_nonneg dist_nonneg]
    refine (dist_triangle _ _ _).trans (add_le_add (h hn le_rfl).2 ?_)
    rw [(AmbientSpace.isometry_embed _).dist_eq, dist_comm]
    exact (Arena.dist_gradeK ..).trans (dist_pack_le ..)

lemma slices (hx : x.Proxy p) (s : t.Span) :
    (x.sliceLow s).Proxy (fun n => Arena.lowOut (p n) (A.anchor _ s)) ∧
    (x.sliceHigh s).Proxy (fun n => Arena.highOut (p n) (A.anchor _ s)) := by
  obtain ⟨a,ha⟩ := hx.localized
  obtain ⟨c,h⟩ := StateSpace.slice_rate (ι := I) t.width a
  obtain ⟨hl,hu,h⟩ := h le_rfl s ha
  have hd := c.decay_fee.add (approx hx)
  constructor
  · refine ⟨⟨_, hl⟩, fun n => ?_, patch hd ((c.ready_eventually 1).mono fun n hn => ?_)⟩
    · have hh := (hx.caps n).lowOut (A.caps_anchor (t := (s:ℝ)) le_rfl le_rfl)
      rw [min_eq_left s.2.1, min_eq_right s.2.2] at hh
      exact hh
    rw [Real.norm_of_nonneg dist_nonneg]
    refine (dist_triangle _ _ _).trans (add_le_add (h hn le_rfl).1 ?_)
    rw [(AmbientSpace.isometry_embed _).dist_eq, dist_comm]
    exact (Arena.dist_gradeQ ..).trans_eq (dist_pack_right ..)
  · refine ⟨⟨_, hu⟩, fun n => ?_, patch hd ((c.ready_eventually 1).mono fun n hn => ?_)⟩
    · have hh := (hx.caps n).highOut (A.caps_anchor (t := (s:ℝ)) le_rfl le_rfl)
      rw [max_eq_right s.2.1, max_eq_left s.2.2] at hh
      exact hh
    rw [Real.norm_of_nonneg dist_nonneg]
    refine (dist_triangle _ _ _).trans (add_le_add (h hn le_rfl).2 ?_)
    rw [(AmbientSpace.isometry_embed _).dist_eq, dist_comm]
    exact (Arena.dist_gradeK ..).trans_eq (dist_pack_right ..)

lemma neg [DecidableEq I] (hx : x.Proxy p) :
    (x.act (-1)).Proxy (fun n => run (Equiv.neg _) (p n)) := by
  let := Fintype.ofFinite I
  refine extend (canonical (StateSpace.localized_act hx.localized ?_)) (fun n => (hx.caps n).run (.neg _))
    ((approx hx).congr fun _ => ?_)
  · simp [Matrix.det_neg]
  · unfold StateSpace.rho
    rw [StateSpace.restrict_neg_one, dist_run]

omit [A.FlagInterpolation] [A.Fold] [StateLaws] [Arena.Facts] in
lemma tends (hx : x.Proxy p) : Tendsto (fun n => AmbientSpace.embed t (p n)) atTop (𝓝 x.val) :=
  tendsto_iff_dist_tendsto_zero.mpr ((limit hx.decay).congr fun _ => dist_comm ..)

omit [Arena.Facts] in
lemma tends_dist (hx : x.Proxy p) (hy : y.Proxy q) :
    Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 (dist x y)) :=
  ((tends hx).dist (tends hy)).congr fun _ => (AmbientSpace.isometry_embed _).dist_eq ..

omit [Arena.Facts] in
lemma tends_length (hx : x.Proxy p) :
    Tendsto (fun n => (radial n).len t (p n)) atTop (𝓝 x.length) := by
  obtain ⟨a,ha⟩ := hx.localized
  obtain ⟨b,hb⟩ := hx.decay
  obtain ⟨c,h⟩ := StateSpace.length_rate (ι := I) a b
  refine tendsto_sub_nhds_zero_iff.mp <| squeeze_zero_norm' ((c.ready_eventually 1).mono fun n hn => ?_)
    c.tendsto_fee
  rw [Real.norm_eq_abs]
  exact (h ha hn le_rfl (radial_mono (by omega))).2 _ ((le_abs_self _).trans (hb n))

variable [DefectSensitivity]

omit [StateLaws] [Arena.Facts] [DefectSensitivity] in
public lemma weighted (I : Type) [Finite I] {f : ℕ → ℝ} (hf : Decays f) (hf' : ∀ n, 0 ≤ f n) :
    Decays fun n => 2 * √(width (Labels (radial (ι := I) n))) * f n := by
  have h : Decays (fun n => width (Labels (radial (ι := I) n)) * f n ^ 2) :=
    ((hf.mul hf).linear_mul.const_mul (Nat.card I * 2 * Real.log Digit.val)).congr fun n => by
      rw [width_radial]
      ring
  exact (h.sqrt.const_mul 2).congr fun n => by
    rw [Real.sqrt_mul (width_nonneg _), Real.sqrt_sq (hf' n), mul_assoc]

omit [Arena.Facts] in
lemma tends_D (hx : x.Proxy p) (hy : y.Proxy q) {s} (hs : 0 ≤ s) :
    Tendsto (fun n => Arena.D (A.shift (p n) (-s)) (q n)) atTop (𝓝 (x.Ds s y).toReal) := by
  have h := StateSpace.tendsto_real_D_rho hs hx.localized hy.localized
  have hd := weighted I ((approx hy).add (approx hx)) (by intro; positivity)
  refine h.congr_dist (limit <| hd.mono fun n => ?_)
  rw [Real.norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
  exact (Arena.defect_lipschitz ..).trans_eq (by rw [A.dist_shift_shift])

omit [StateLaws] [DefectSensitivity] in
public lemma neg_defect {A : Arena} {X : Type} [AddCommGroup X] (x y : A X) :
    Arena.D (run (Equiv.neg X) x) y = Arena.defect (fun a => -a) y x :=
  Arena.defect_run_target (.neg X) _ _ _

lemma tends_neg [DecidableEq I] (hx : x.Proxy p) (hy : y.Proxy q) :
    Tendsto (fun n => Arena.defect (fun a => -a) (q n) (p n)) atTop (𝓝 ((x.act (-1)).D y).toReal) :=
  (tends_D (neg hx) hy le_rfl).congr fun _ => by rw [neg_zero, A.shift_zero, neg_defect]

theorem rules : ProxyRules A t I where
  canonical := canonical
  tensor := tensor
  reindex := reindex
  lowOut hx hy := (outputs hx hy).1
  highOut hx hy := (outputs hx hy).2
  gradeQ := gradeQ
  gradeK := gradeK
  shift := shift
  sliceLow hx s := (slices hx s).1
  sliceHigh hx s := (slices hx s).2
  approx := approx
  tendsto_dist := tends_dist
  tendsto_length := tends_length
  tendsto_D := tends_D
  tendsto_neg := tends_neg

end

section

variable [Digit] [Arena.Facts] [DefectSensitivity] [StateLaws]
variable {α : Type} {B : Batch α} [B.VanishingBatch] {u}
variable {t : Therm} {I : Type} [Finite I] {x y : BandFamily B t I}
variable {p q : Raw (B.deepIn u) (FullLabels I)}

omit [Arena.Facts] in
lemma Dshift (hx : x.Proxy p) (hy : y.Proxy q) {s} (hs : 0 ≤ s) :
    (p.shift (-s)).D q = B.belowIn u (x.Dshift s y) :=
  u.eq_of_tendsto B.toScale <| (Eventually.and hx hy).mono fun _ h => tends_D h.1 h.2 hs

omit [Arena.Facts] in
lemma D (hx : x.Proxy p) (hy : y.Proxy q) : p.D q = B.belowIn u (x.D y) := by
  have e : p.shift 0 = p := funext fun _ => Arena.shift_zero _ _
  have h := Dshift hx hy le_rfl
  rw [neg_zero, e] at h
  exact h

lemma sign (hx : x.Proxy p) (hy : y.Proxy q) :
    Raw.defect (fun _ a => -a) q p = B.belowIn u (x.sign.D y) := by
  classical
  apply u.eq_of_tendsto B.toScale
  apply (Eventually.and hx hy).mono
  intro i h
  unfold BandFamily.sign BandFamily.act
  have hn := tends_neg h.1 h.2
  unfold StateSpace.D at hn
  exact hn

omit [Arena.Facts] [DefectSensitivity] in
lemma sq (hx : x.Proxy p) (hy : y.Proxy q) : p.sq q = B.belowIn u (x.sq y) :=
  u.eq_of_tendsto B.toScale <| (Eventually.and hx hy).mono fun _ h => (tends_dist h.1 h.2).pow 2

lemma live (hx : x.Proxy p) : p.Live ↔ x.Live := by
  have hd : p.D p = 0 ↔ x.D x = 0 := (D hx hx).symm ▸ RK.below_zero_iff _
  constructor
  · intro h
    have hz := h.self_neg
    rw [sign hx hx] at hz
    exact ⟨hx.localized, hd.mp h.self_id, (RK.below_zero_iff (u.rk B.U)).mp hz⟩
  · exact fun h => ⟨⟨_,_,hx.caps⟩, hd.mpr h.self, by simp [sign hx hx,h.sign]⟩

theorem scale : ProxyScale B t I where
  Dshift := Dshift
  D := D
  sign := sign
  sq := sq
  live := live
  length {x y u p q} hx hy := by
    unfold Raw.length BandFamily.length
    rw [← Scale.eval_sub, ← Scale.eval_sub]
    apply u.eq_of_tendsto B.toScale
    refine (Eventually.and hx hy).mono fun i h =>
      ((tends_length h.1).sub (tends_length h.2)).congr fun n => ?_
    unfold DigitBand.len
    exact sub_sub_sub_cancel_right ..
  obj {x u p} h l := by
    have g : x.Proxy (x.fullIn u) := Eventually.mono l.localized fun _ => canonical
    rw [((live h).mpr l).shows.eq_iff ((live g).mpr l).shows]
    constructor
    · rw [D h g, l.self, map_zero]
    · rw [D g h, l.self, map_zero]

end

public theorem robustDefect_holds : Arena.Facts → DefectSensitivity → StateLaws → Robust := by
  intro _ _ _
  exact { rules := fun _ _ _ _ _ => rules
          scale := fun _ _ _ _ => scale }

end Verify
end FullBand
end OAI.NumberTheory.Transcendence.PeriodBounds
