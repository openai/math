module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Listen
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open scoped InnerProductSpace
attribute [local instance] room_light room_open
variable [Fact (0 < s)]
variable {A T D : Amp (GL2 (Ade K))}

open InnerProductSpace

private lemma closed_integral {X E : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (S : Submodule ℂ E) (cl : IsClosed (S : Set E))
    {f : X → E} (hi : Integrable f μ) (h : ∀ x, f x ∈ S) :
    (∫ x, f x ∂μ) ∈ S := by
  have : IsClosed (S : Set E) := cl
  have eqn y : S.mkQL y = 0 ↔ y ∈ S := Submodule.Quotient.mk_eq_zero S
  rw [← eqn, ← S.mkQL.integral_comp_comm hi]
  simp [show ∀ x, S.mkQL (f x) = 0 from fun x => (eqn _).mpr (h x)]

private lemma bochner_gram {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : G → H} (c : Continuous u) (b : ∃ M : ℝ, ∀ x, ‖u x‖^2 ≤ M)
    (μ : Measure G) [IsFiniteMeasure μ] :
    ∃ P : H →L[ℂ] H, IsCompactOperator P ∧
      ∀ v w, ⟪v, P w⟫_ℂ = ∫ x, star ⟪u x, v⟫_ℂ * ⟪u x, w⟫_ℂ ∂μ := by
  let S := compactOperator (RingHom.id ℂ) H H
  have cl : IsClosed (S : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
  have mem (v : H) : rankOne ℂ v v ∈ S := by
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ v)
  let f x := rankOne ℂ (u x) (u x)
  have cf : Continuous f := by
    exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
      ((innerSL ℂ).continuous.comp c)).clm_apply c
  obtain ⟨M,h⟩ := b
  have hi : Integrable f μ := (integrable_const M).mono' cf.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      change ‖rankOne ℂ (u x) (u x)‖ ≤ M
      rw [norm_rankOne, ← sq]; exact h x)
  let p := ∫ x, f x ∂μ
  refine ⟨p, closed_integral S cl hi (fun x => mem (u x)), fun v w => ?_⟩
  let test : (H →L[ℂ] H) →L[ℂ] ℂ := innerSL ℂ v ∘L ContinuousLinearMap.apply ℂ H w
  have e := test.integral_comp_comm (𝕜 := ℂ) (Fₗ := ℂ) hi
  calc
    _ = ∫ x, test (f x) ∂μ := e.symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
      change ⟪v, rankOne ℂ (u x) (u x) w⟫_ℂ = _
      rw [rankOne_apply, inner_smul_right, mul_comm, ← inner_conj_symm]
      rfl)

private def pickup (a : Soft s A) (v : Ear K s) : voices K s :=
  ⟨fun x => ⟪a.tap x,v⟫_ℂ, by
    obtain ⟨M,h⟩ := a.tap_sq
    refine ⟨a.tap_cont.inner continuous_const, fun γ x => ?_, √M * ‖v‖, fun x => ?_⟩
    · exact congrArg (fun z => ⟪z,v⟫_ℂ) (a.tap_period γ x)
    · exact (norm_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (h x)) (norm_nonneg _))⟩

/-- Gram of a soft amplitude as a compact symmetric operator on all L².
Its range lives in bounded continuous periodic voices; there it realizes
the convolution product. -/
lemma Soft.gram (a : Soft s A) :
    ∃ P : Ear K s →L[ℂ] Ear K s,
      IsCompactOperator P ∧ P.IsSymmetric ∧
      (∀ v, ∃ f, mic f = P v) ∧
      (∀ f, P (mic f) = mic (sound s (star A * A) f)) ∧
      (∀ v, P v = 0 → ∀ x, ⟪a.tap x,v⟫_ℂ = 0) := by
  obtain ⟨P,c,h⟩ := bochner_gram a.tap_cont a.tap_sq (room K s)
  let R := pickup a
  have pairs v w : ⟪v,P w⟫_ℂ = ⟪mic (R v), mic (R w)⟫_ℂ := by
    rw [h,mic_inner]
    rfl
  have testmic (f : voices K s) : R (mic f) = sound s A f :=
    Subtype.ext (funext fun x => a.tap_test x f)

  have formula w : P w = mic (sound s (star A) (R w)) := by
    let g := sound s (star A) (R w)
    let z := P w - mic g
    have perp f : ⟪mic f,z⟫_ℂ = 0 := by
      rw [show z = P w - mic (sound s (star A) (R w)) from rfl,
        inner_sub_right, pairs, testmic, sound_adjoint (star A), star_star, sub_self]
    have rz : R z = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      change ⟪a.tap x,z⟫_ℂ = 0
      obtain ⟨f,e⟩ := a.tap_mic x
      rw [e,perp]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change ⟪z,P w - mic g⟫_ℂ = 0
    rw [inner_sub_right, pairs, rz, map_zero, inner_zero_left,
      inner_eq_zero_symm.mp (perp g), sub_zero]
  refine ⟨P,c,fun v w => ?_, fun w => ⟨_,(formula w).symm⟩,fun f => ?_,fun v hv x => ?_⟩
  · change ⟪P v,w⟫_ℂ = ⟪v,P w⟫_ℂ
    rw [← inner_conj_symm,pairs,inner_conj_symm,pairs]
  · rw [formula,testmic,map_mul,Module.End.mul_apply]
  · have e := pairs v v
    rw [hv, inner_zero_right] at e
    have rz : R v = 0 := mic_inj (by rw [map_zero]; exact inner_self_eq_zero.mp e.symm)
    change (R v).val x = 0
    rw [rz]
    rfl

end OAI.NumberTheory.RankCircuits.LT.Kernel
