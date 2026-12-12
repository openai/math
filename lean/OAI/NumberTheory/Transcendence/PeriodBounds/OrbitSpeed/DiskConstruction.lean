module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.UnitaryCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SpeedBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ClosedCosts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The disk fields

Bridge between Lipschitz speeds of fields and SU orbits.
For boosts compare Island.Rotor in IteratedPeriods; we'll instead derive a lift
from CyclicCoordinates and the inverse function theorem.
Uses KeelAxis, Pitch and the pointed variant of the argument in KeelPlane d_eq;
cf CuspComparison.Steam also for fixed-distance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter SurfaceMetric
open scoped Matrix.Norms.Frobenius ComplexConjugate Topology UpperHalfPlane MatrixGroups

local notation "I₀" => UpperHalfPlane.I
local notation "Sl" => SL(2, ℝ)

namespace Boom

def pull : ℂ →L[ℝ] Two :=
  CyclicCoordinates.lift.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)

lemma pull_eq (z : ℂ) : pull z = twoByTwo 0 z (conj z) 0 := by
  change twoByTwo ⟨0,0⟩ z (conj z) ⟨0,-0⟩ = _
  rw [neg_zero]; rfl

lemma pull_bound (z : ℂ) : ‖pull z‖ ≤ 2 * ‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [frob_sq, pull_eq]
  simp [twoByTwo]
  nlinarith

def test (z : ℂ) : Two := CyclicCoordinates.play (z,0)

lemma test_dot : Dot special test pull := Dot.su (ContinuousLinearMap.inl ℝ ℂ ℝ)
lemma test_zero : test 0 = 1 := test_dot.base
lemma test_deriv : HasStrictFDerivAt test pull 0 :=
  test_dot.smooth.hasStrictFDerivAt' test_dot.jet (by simp)

def h (z : ℂ) := (test z true true)⁻¹

open scoped ContDiff in
lemma h_smooth : ContDiffAt ℝ ω h 0 :=
  ((Matrix.entryLinearMap ℝ ℂ true true).toContinuousLinearMap.contDiff.contDiffAt.comp
    _ test_dot.smooth).inv (show test 0 true true ≠ 0 by simp [test_zero])

lemma h_deriv : ContDiffAt ℝ 1 h 0 := h_smooth.of_le le_top

def push := id * h

lemma push_zero : push 0 = 0 := zero_mul _

lemma tangent :
    HasStrictFDerivAt push (ContinuousLinearEquiv.refl ℝ ℂ).toContinuousLinearMap 0 := by
  simpa [h, test_zero] using! (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).mul
    (h_deriv.hasStrictFDerivAt (by simp))

def back := tangent.localInverse _ _ _

lemma back_zero : back 0 = 0 := by
  nth_rw 1 [← push_zero]
  exact tangent.localInverse_apply_image

lemma back_deriv : HasStrictFDerivAt back (ContinuousLinearMap.id ℝ ℂ) 0 := by
  rw [← push_zero]
  exact tangent.to_localInverse

def boost := test ∘ back

lemma boost_zero : boost 0 = 1 := by simp [boost,back_zero,test_zero]

lemma boost_deriv : HasStrictFDerivAt boost pull 0 :=
  (show HasStrictFDerivAt _ pull (back 0) from back_zero.symm ▸ test_deriv).comp 0 back_deriv

lemma good : ∀ᶠ z in 𝓝 0, boost z ∈ special ∧ Hits (boost z) z := by
  have e : ∀ᶠ z in 𝓝 0, push (back z) = z := by
    rw [← push_zero]
    exact tangent.eventually_right_inverse
  have he : ContinuousAt (fun z => boost z true true) 0 :=
    (Matrix.entryLinearMap ℝ ℂ true true).continuous_of_finiteDimensional.continuousAt.comp
      boost_deriv.continuousAt
  have hb : Tendsto back (𝓝 0) (𝓝 0) := by simpa [back_zero] using back_deriv.continuousAt.tendsto
  filter_upwards [hb.eventually test_dot.ok, he.eventually_ne (show _ ≠ 0 by simp [boost_zero]), e]
    with z hs hn heq
  refine ⟨hs,hn,(div_eq_iff hn).mp ?_⟩
  have : boost z false true = back z := congrArg Prod.fst (CyclicCoordinates.read_play (back z, 0))
  rw [this,div_eq_mul_inv]; exact heq

lemma pull_est : ∀ᶠ z in 𝓝 0, ‖boost z - 1‖ ≤ 3 * ‖z‖ := by
  filter_upwards [boost_deriv.hasFDerivAt.isLittleO.bound zero_lt_one] with z h
  simp only [boost_zero, sub_zero, one_mul] at h
  calc
    _ ≤ ‖boost z - 1 - pull z‖ + ‖pull z‖ := sub_le_iff_le_add.mp (norm_sub_norm_le ..)
    _ ≤ ‖z‖ + 2 * ‖z‖ := add_le_add h (pull_bound z)
    _ = _ := by ring

lemma aperture_radius (z : ℍ) :
    ‖aperture z‖ = Real.tanh (dist z I₀ / 2) := by
  rw [← Axis.norm_disk, aperture, ← neg_sub, neg_div, norm_neg, add_comm]; rfl

lemma aperture_small (z : ℍ) : ‖aperture z‖ ≤ dist z I₀ := by
  rw [aperture_radius, Real.tanh_eq]
  apply (div_le_iff₀ (by positivity)).mpr
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-dist z I₀))
    (Real.exp_pos (dist z I₀ / 2)).le
  rw [← Real.exp_add, show dist z I₀ / 2 + -dist z I₀ = -(dist z I₀ / 2) by ring] at e
  linarith [mul_nonneg (dist_nonneg (x := z) (y := I₀)) (Real.exp_pos (-(dist z I₀ / 2))).le]

lemma hits_dist {z : ℍ} {g : Two} (hg : g ∈ special) (hz : Hits g (aperture z)) :
    dist z I₀ ≤ 2 * ‖g - 1‖ := by
  let a := ‖g true true‖
  let b := ‖g false true‖
  let t := dist z I₀ / 2
  have ht : 0 ≤ t := by unfold t; positivity
  have det : a^2 - b^2 = 1 := by
    unfold a b; rw [hg.2.1, Complex.norm_conj]; exact (special_coord hg).2
  have h : b * Real.cosh t = Real.sinh t * a := by
    rw [show b = Real.tanh t * a by unfold b; rw [hz.2, norm_mul, aperture_radius],
      Real.tanh_eq_sinh_div_cosh]
    field_simp
  have q : Real.sinh t ^ 2 = b ^ 2 := by
    linear_combination b^2 * (Real.cosh_sq_sub_sinh_sq t) - Real.sinh t ^ 2 * det -
      (b * Real.cosh t + Real.sinh t * a) * h
  have le : t ≤ b := (Real.self_le_sinh_iff.mpr ht).trans
    (le_of_sq_le_sq q.le (norm_nonneg _))
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  apply le.trans
  refine le_trans ?_ (frob_entry (g - 1) false true)
  change ‖g false true‖ ≤ ‖g false true - 0‖
  rw [sub_zero]

end Boom

variable [Digit] {A : Arena} {t : Therm}
local notation "N" => ComplexState A t Unit
local notation "Y" => ComplexState A t Bool

namespace Rotation
variable (R : Rotation)
include R

omit [Digit] in
lemma vet_wire (g : Sl) : (wireRot g).det ≠ 0 := special_det (R.wire_mem g)

variable [A.FlagInterpolation] [A.Fold] [StateLaws] {a b : ComplexState A t Unit} {C : ℝ}

lemma label (g : Sl) (x : Y) : x.act (labelRot g) = x.wire (wireRot g) := by
  rw [R.label_eq, StateSpace.wire_eq_label, StateSpace.label]

lemma pair_I (a b : N) : pairDisk a b I₀ = pair a b := by
  have e : (I₀).toSL2R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [pairDisk, e, R.wire_one, StateSpace.wire_one]

lemma pair_move (ha : a.Maxwell) (hb : b.Maxwell) {g : Sl} {z : ℍ} (h : g • I₀ = z) :
    pairDisk a b z = (pair a b).wire (wireRot g) := by
  let k := g⁻¹ * z.toSL2R
  obtain ⟨u,hu,hk⟩ := (R.stabilizer k).mp (by
    unfold k; rw [mul_smul, z.toSL2R_smul_I, ← h, inv_smul_smul])
  rw [pairDisk, ← show g * k = z.toSL2R by simp [k], R.wire_mul,
    StateSpace.wire_mul (R.vet_wire _) (R.vet_wire _), hk, ← split_eq, phase_fix ha hb hu (by simpa)]

lemma projection (ha : a.Maxwell) (hb : b.Maxwell) {z : ℍ}
    {M : Two} (hm : M ∈ special) (h : Hits M (aperture z)) :
    pairDisk a b z = (pair a b).wire M := by
  obtain ⟨g,rfl⟩ := R.onto M hm
  exact R.pair_move ha hb ((R.hit z g).mp h)

lemma pair_smul (ha : a.Maxwell) (hb : b.Maxwell) (g : Sl) (z : ℍ) :
    pairDisk a b (g • z) = (pairDisk a b z).wire (wireRot g) := by
  have h : (g * z.toSL2R) • I₀ = g • z := by rw [mul_smul,z.toSL2R_smul_I]
  rw [R.pair_move ha hb h, R.wire_mul, StateSpace.wire_mul (R.vet_wire _) (R.vet_wire _), pairDisk]

lemma scene_act (x : Y) (g : Sl) :
    (x.act toF).act (scene Bool g) = (x.wire (wireRot g)).act toF := by
  rw [← StateSpace.act_mul (by simp) R.toF_det, ← R.intertwine, StateSpace.act_mul R.toF_det (R.label_det _),
    R.label]

lemma disk_smul (ha : a.Maxwell) (hb : b.Maxwell) (g : Sl) (z : ℍ) :
    disk a b (g • z) = (disk a b z).act (scene Bool g) := by
  rw [disk,disk,R.scene_act,R.pair_smul ha hb]

lemma disk_unique {f : ℍ → Y}
    (hom : ∀ (g : Sl) (z : ℍ), f (g • z) = (f z).act (scene Bool g))
    (base : f I₀ = (pair a b).act toF) : f = disk a b := by
  funext z
  conv_lhs => rw [← z.toSL2R_smul_I, hom, base, R.scene_act]
  rfl

lemma disk_dist (a b c d : N) (z : ℍ) :
    dist (disk a b z) (disk c d z) = dist (pair a b) (pair c d) := by
  rw [disk,disk,(StateSpace.isometry_act R.toF_det).dist_eq,pairDisk,pairDisk,
    (StateSpace.isometry_wire (R.vet_wire _)).dist_eq]

lemma pair_dist (a b : N) (z w : ℍ) :
    dist (disk a b z) (disk a b w) = dist (pairDisk a b z) (pairDisk a b w) :=
  (StateSpace.isometry_act R.toF_det).dist_eq ..

lemma pair_bound (h : DiskBound a b C) : LipschitzWith C.toNNReal (pairDisk a b) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [← R.pair_dist]; exact h.2.dist_le_mul ..

lemma center_rate (ha : a.Maxwell) (hb : b.Maxwell) (h : SUCap (pair a b) C) :
    Tilt (𝓝 I₀) (fun z => dist (pairDisk a b I₀) (pairDisk a b z)) (dist I₀) (10 * C) := by
  intro D hD
  have pos : 0 < D := by linarith [h.1]
  have ca : Tendsto (fun z : ℍ => aperture z) (𝓝 I₀) (𝓝 0) := by
    rw [← R.center]
    exact (R.aperture_hol (I₀).2).1.continuousAt.tendsto.comp
      (UpperHalfPlane.continuous_coe.tendsto I₀)
  have cb := Boom.boost_deriv.continuousAt.tendsto.comp ca
  rw [Boom.boost_zero] at cb
  filter_upwards [ca.eventually Boom.good, ca.eventually Boom.pull_est,
    cb.eventually (h.2 (D / 3 - C) (by linarith))] with z hz est bd
  rw [dist_comm, R.projection ha hb hz.1 hz.2, R.pair_I,dist_comm I₀]
  apply (bd hz.1).trans
  rw [add_sub_cancel]
  grw [Function.comp_apply, est, Boom.aperture_small]; exact le_of_eq (by ring)

lemma bound (ha : a.Maxwell) (hb : b.Maxwell) (h : SUCap (pair a b) C) :
    DiskBound a b (10 * C) := by
  have pos := mul_nonneg (by norm_num : (0:ℝ) ≤ 10) h.1
  refine ⟨pos,LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  rw [Real.coe_toNNReal _ pos,R.pair_dist]
  obtain ⟨f,hf,hz,hw⟩ := Axis.line z w
  have E : dist (pairDisk a b (f 0)) (pairDisk a b (f (dist z w))) ≤
      (10 * C) * dist 0 (dist z w) := by
    refine dist_le_of_pointed (f := pairDisk a b ∘ f) convex_univ
      (fun t _ D hD => ?_) (Set.mem_univ _) (Set.mem_univ _)
    let g := (f t).toSL2R⁻¹
    have hg : g • f t = I₀ := (inv_smul_eq_iff.mpr (f t).toSL2R_smul_I.symm)
    have hi := (isometry_smul ℍ g).comp hf
    have tend : Tendsto (fun s => g • f s) (𝓝 t) (𝓝 I₀) := by rw [← hg]; exact hi.continuous.tendsto t
    filter_upwards [tend.eventually (R.center_rate ha hb h D hD)] with s hs
    rw [← hg, R.pair_smul ha hb, R.pair_smul ha hb, (StateSpace.isometry_wire (R.vet_wire g)).dist_eq,
      (isometry_smul ℍ g).dist_eq, hf.dist_eq] at hs
    exact hs
  simpa [hz,hw,abs_of_nonneg dist_nonneg] using E

lemma suCap_base (ha : a.Maxwell) (hb : b.Maxwell) (hc : 0 ≤ C)
    (h : ∀ᶠ z in 𝓝 I₀, dist (disk a b z) (disk a b I₀) ≤ C * dist z I₀) :
    SUCap (pair a b) (10 * C) := by
  refine ⟨by positivity, fun ε he => ?_⟩
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (1 : Two) (half_pos hδ)] with M hM hm
  obtain ⟨g,rfl⟩ := R.onto M hm
  have hz := (R.hit _ g).mpr rfl
  have e := Boom.hits_dist hm hz
  rw [Metric.mem_ball,dist_eq_norm] at hM
  have b := h (e.trans_lt ((lt_div_iff₀' (by norm_num)).mp hM))
  rw [R.pair_dist,R.projection ha hb hm hz,R.pair_I] at b
  grw [b,e]
  rw [← mul_assoc]; gcongr; linarith

lemma suCap (ha : a.Maxwell) (hb : b.Maxwell) (h : DiskBound a b C) :
    SUCap (pair a b) (10 * C) :=
  R.suCap_base ha hb h.1 (.of_forall fun z => by
    simpa [Real.coe_toNNReal _ h.1] using h.2.dist_le_mul z I₀)

lemma diskLip (ha : a.Maxwell) (hb : b.Maxwell) :
    SULip (pair a b) ↔ LocallyLipschitz (disk a b) := by
  refine ⟨fun ⟨_,h⟩ => (R.bound ha hb h).2.locallyLipschitz, fun h => ?_⟩
  obtain ⟨B,s,hs,h⟩ := h I₀
  exact ⟨_, R.suCap_base ha hb B.2 (eventually_mem_set.mpr hs |>.mono fun z hz =>
    h.dist_le_mul _ hz _ (mem_of_mem_nhds hs))⟩

lemma disk_dial (a b : N) (s : ℝ) (z : ℍ) :
    disk (a.dial s) (b.dial s) z = (disk a b z).dial s := by
  simp only [disk,pairDisk, ← dial_pair, ← R.label,
    StateSpace.act_dial (R.label_det _), StateSpace.act_dial R.toF_det]

lemma dial (h : DiskBound a b C) (s : ℝ) : DiskBound (a.dial s) (b.dial s) C := by
  refine ⟨h.1,LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  rw [R.disk_dial,R.disk_dial,(StateSpace.isometry_dial s).dist_eq]
  exact h.2.dist_le_mul ..

end Rotation

lemma lip_pair [StateLaws] [A.FlagInterpolation] [A.Fold] : LipschitzWith 2 (fun p : N × N => pair p.1 p.2) := by
  exact SurfaceEnergy.FieldRecovery.pair_lip (p := pair) (fun a c b d => dist_pair a b c d)

lemma continuous_pair [A.FlagInterpolation] [A.Fold] [StateLaws] : Continuous (fun p : N × N => pair p.1 p.2) :=
  lip_pair.continuous

variable [A.FlagInterpolation] [A.Fold] [StateLaws]

lemma Rotation.closed (R : Rotation) (C : ℝ) : IsClosed {p : N × N | DiskBound p.1 p.2 C} := by
  have h : IsClosed { _p : N × N | 0 ≤ C } := isClosed_le continuous_const continuous_const
  refine h.inter ((isClosed_setOfPred_lipschitzWith C.toNNReal).preimage
    (show Continuous (fun p : N × N => disk p.1 p.2) from continuous_pi fun z => ?_))
  exact (StateSpace.isometry_act R.toF_det).continuous.comp
    ((StateSpace.isometry_wire (R.vet_wire _)).continuous.comp continuous_pair)

lemma Rotation.facts (R : Rotation) : DiskFacts (A := A) (t := t) where
  pair_I := R.pair_I
  disk_I a b := by rw [disk, R.pair_I]
  pair_smul := R.pair_smul
  projection := R.projection
  label := R.label
  disk_smul := R.disk_smul
  disk_unique := R.disk_unique
  disk_dist := R.disk_dist
  diskLip := R.diskLip
  bound ha hb := R.bound ha hb
  pair_bound := R.pair_bound
  suCap ha hb := R.suCap ha hb
  dial := R.dial
  closed := R.closed

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
