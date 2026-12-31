module

public import OAI.Probability.Langlands.Empirical
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Uncentered empirical second moment: convergence and mode detection
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace OAI.Probability.Langlands.GridSpectrum

open scoped RealInnerProductSpace
open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma compact_outer (x : H) : IsCompactOperator (outer x) := by
  have e : ⇑(outer x) = (fun c : ℝ ↦ c • x) ∘ id ∘ innerSL ℝ x := by
    ext; simp only [outer,rankOne_apply]; rfl
  rw [e]
  exact (isCompactOperator_id.comp_clm _).continuous_comp (by fun_prop)

lemma Empirical.compact [CompleteSpace H] {Q : H →L[ℝ] H} {x : ℕ → H} (h : Empirical Q x) :
    IsCompactOperator Q := by
  let M := compactOperator (RingHom.id ℝ) H H
  have c : IsClosed (M : Set (H →L[ℝ] H)) := isClosed_setOfPred_isCompactOperator
  exact c.mem_of_tendsto h (.of_forall fun _ ↦ M.smul_mem _ (M.sum_mem fun _ _ ↦ compact_outer _))

variable [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H}

def momentOp (μ : Measure H) : H →L[ℝ] H := ∫ x, outer x ∂μ

omit [CompleteSpace H] in
lemma integrable_outer [IsProbabilityMeasure μ] (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) :
    Integrable outer μ := by
  refine Integrable.of_bound continuous_outer.aestronglyMeasurable 1 ?_
  filter_upwards [hb] with x hx
  rw [outer,norm_rankOne]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hx

lemma strong {A B V : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V]
    {P : Measure A} {ν : Measure B} {X : ℕ → A → B} {f : B → V}
    (h : ∀ i, MeasurePreserving (X i) P ν)
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) P))
    (mf : Measurable f) (hf : Integrable f ν) :
    ∀ᵐ s ∂P, Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (X i s))
      atTop (𝓝 (∫ b, f b ∂ν)) := by
  have hd (i) : IdentDistrib (X i) (X 0) P P :=
    ⟨(h i).measurable.aemeasurable,(h 0).measurable.aemeasurable,
      (h i).map_eq.trans (h 0).map_eq.symm⟩
  have e : ∫ b, f b ∂ν = ∫ s, f (X 0 s) ∂P := by
    rw [← (h 0).map_eq, integral_map (h 0).measurable.aemeasurable
      ((h 0).map_eq.symm ▸ hf.aestronglyMeasurable)]
  rw [e]
  exact strong_law_ae (fun i ↦ f ∘ X i) ((h _).integrable_comp_of_integrable hf)
    (fun _ _ h ↦ (hi h).comp mf mf) (fun i ↦ (hd i).comp mf)

variable (hμ : Integrable outer μ)
include hμ

omit [SecondCountableTopology H] in
lemma ae_empirical {A : Type*} [MeasurableSpace A] {P : Measure A} {X : ℕ → A → H}
    (h : ∀ i, MeasurePreserving (X i) P μ)
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) P)) :
    ∀ᵐ s ∂P, Empirical (momentOp μ) (fun i ↦ X i s) := by
  borelize (H →L[ℝ] H)
  exact strong h hi continuous_outer.measurable hμ

omit [SecondCountableTopology H] [BorelSpace H] in
lemma moment_entry (v w : H) :
    ⟪w,momentOp μ v⟫ = ∫ x, ⟪x,v⟫ * ⟪x,w⟫ ∂μ ∧
    Integrable (fun x ↦ ⟪x,v⟫ * ⟪x,w⟫) μ := by
  let T := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ H v)
  have e (x : H) : ⟪x,v⟫ * ⟪x,w⟫ = T (outer x) := by
    change _ = ⟪w,outer x v⟫
    rw [outer,rankOne_apply,real_inner_smul_right,real_inner_comm x w]
  simp only [e]
  exact ⟨(T.integral_comp_comm hμ).symm, T.integrable_comp hμ⟩

omit [SecondCountableTopology H] [BorelSpace H] in
lemma symmetric : (momentOp μ).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪momentOp μ v,w⟫ = ⟪v,momentOp μ w⟫
  rw [real_inner_comm, (moment_entry hμ v w).1, (moment_entry hμ w v).1]
  simp only [mul_comm]

omit [SecondCountableTopology H] [BorelSpace H] in
lemma null_dir (v : H) (hv : v ∈ eig (momentOp μ) 0) :
    ∀ᵐ x ∂μ, ⟪v,x⟫ = 0 := by
  have ev : momentOp μ v = (0:ℝ) • v := Module.End.mem_eigenspace_iff.mp hv
  obtain ⟨e,hi⟩ := moment_entry hμ v v
  rw [ev,zero_smul,inner_zero_right] at e
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ ↦ mul_self_nonneg _) hi).mp e.symm] with x hx
  rw [real_inner_comm]
  exact mul_self_eq_zero.mp hx

omit [BorelSpace H] in
theorem detect_mode [IsProbabilityMeasure μ]
    (hk : IsCompactOperator (momentOp μ))
    (hv : ¬ ∀ᵐ p ∂μ.prod μ, p.1 = p.2) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ v ∈ eig (momentOp μ) c,
      ¬ ∀ᵐ p ∂μ.prod μ, ⟪v,p.1⟫ = ⟪v,p.2⟫ := by
  by_contra! h
  apply hv
  filter_upwards [Measure.support_mem_ae (μ := μ.prod μ)] with p hp
  suffices p.1 - p.2 ∈ (⨆ c, eig (momentOp μ) c)ᗮ by
    unfold eig at this
    rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hk (symmetric hμ),
      Submodule.mem_bot, sub_eq_zero] at this
  rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  intro c v hvc
  rw [inner_sub_right,sub_eq_zero]
  refine Measure.support_subset_of_isClosed
    (t := {p : H × H | ⟪v,p.1⟫ = ⟪v,p.2⟫}) (isClosed_eq (by fun_prop) (by fun_prop)) ?_ hp
  by_cases hc : c = 0
  · subst c
    have hz := null_dir hμ _ hvc
    exact ((Measure.quasiMeasurePreserving_fst.ae hz).and
      (Measure.quasiMeasurePreserving_snd.ae hz)).mono fun p e ↦ e.1.trans e.2.symm
  · exact h c hc v hvc

end OAI.Probability.Langlands.GridSpectrum
