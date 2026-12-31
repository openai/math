module

public import OAI.NumberTheory.Langlands.Plaques.WeightAction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Correlations of weights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open MeasureTheory Set Topology

variable {J D H : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable [MeasurableSpace D] [MeasurableSpace H]
variable (P : Plaques J D)

def Meas : Prop := ∀ s ∈ P.small, MeasurableSet s

variable {P}

lemma Meas.weight (m : P.Meas) (x : P.weights) : Measurable x.val := by
  refine P.weight_test (fun x => Measurable x.val) ?_ measurable_const ?_ ?_ ?_ x
  · apply IsSeqClosed.isClosed
    intro z z' hz e
    exact measurable_of_tendsto_metrizable hz (tendsto_pi_nhds.mpr fun d =>
      ((evalCLM d).continuous.tendsto _).comp (tendsto_subtype_rng.mp e))
  · intro s h
    exact measurable_const.indicator (m s h)
  · intro x y hx hy
    exact hx.add hy
  · intro r x hx
    exact measurable_const.smul hx

namespace Meas

variable (m : P.Meas) (μ : Measure D) [IsProbabilityMeasure μ]

include m in
lemma integrable (x : P.weights) : Integrable x.val μ :=
  Integrable.of_bound (m.weight x).aestronglyMeasurable ‖x‖
    (Filter.Eventually.of_forall (norm_apply_le x.val))

variable (ν : Measure H) [IsFiniteMeasure ν] {f g : H → D}

omit [MeasurableSpace D] in
lemma pointwise (x y : P.weights) (d d' : D) :
    ‖x.val d * y.val d'‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_mul]
  exact mul_le_mul (norm_apply_le _ _) (norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)

include m in
lemma kernel_int (hf : Measurable f) (hg : Measurable g) (x y : P.weights) :
    Integrable (fun h => x.val (f h) * y.val (g h)) ν :=
  Integrable.of_bound (((m.weight x).comp hf).mul
    ((m.weight y).comp hg)).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun _ => pointwise x y _ _)

omit [MeasurableSpace D] in
lemma kernel_bound (x y : P.weights) :
    ‖∫ h, x.val (f h) * y.val (g h) ∂ν‖ ≤ ν.real univ * ‖x‖ * ‖y‖ := by
  rw [mul_assoc,mul_comm]
  exact norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall fun _ => pointwise x y _ _)

def kernel (hf : Measurable f) (hg : Measurable g) :
    P.weights →L[ℂ] P.weights →L[ℂ] ℂ :=
  (LinearMap.mk₂ ℂ (fun x y : P.weights => ∫ h, x.val (f h) * y.val (g h) ∂ν)
    (fun x y z => by
      simpa [add_mul] using integral_add (m.kernel_int ν hf hg x z)
        (m.kernel_int ν hf hg y z))
    (fun c x y => by simp [mul_assoc, integral_const_mul])
    (fun x y z => by
      simpa [mul_add] using integral_add (m.kernel_int ν hf hg x y)
        (m.kernel_int ν hf hg x z))
    (fun c x y => by simp [mul_left_comm _ c, integral_const_mul])).mkContinuous₂
      (ν.real univ) (fun x y => kernel_bound ν x y)

lemma kernel_apply (hf : Measurable f) (hg : Measurable g) (x y : P.weights) :
    m.kernel ν hf hg x y = ∫ h, x.val (f h) * y.val (g h) ∂ν := rfl

variable {shift : D → H → D} (hs : Measurable (Function.uncurry shift))

def kernelOffset : P.weights →L[ℂ] P.weights →L[ℂ] ℂ :=
  m.kernel (ν.prod μ) measurable_snd (hs.comp measurable_swap)

lemma kernelOffset_apply (x y : P.weights) :
    m.kernelOffset μ ν hs x y = ∫ g, ∫ d, x.val d * y.val (shift d g) ∂μ ∂ν :=
  integral_prod _ (m.kernel_int (ν.prod μ) measurable_snd (hs.comp measurable_swap) x y)

include m hs in
lemma kernelOffset_int (x y : P.weights) :
    Integrable (fun g => ∫ d, x.val d * y.val (shift d g) ∂μ) ν :=
  (m.kernel_int (ν.prod μ) measurable_snd (hs.comp measurable_swap) x y).integral_prod_left

end Meas
end OAI.NumberTheory.Langlands.Plaques

namespace OAI.NumberTheory.Langlands.Plaques

open Set Filter Topology

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable (P : Plaques J D)

/-- C₀ functions can be uniformly approximated if at every point there's a
small patch in which they vary little. -/
lemma closure_of_patches [TopologicalSpace D] (f : BFun D)
    (vanish : Tendsto f (cocompact _) (𝓝 0))
    (patch : ∀ ε : ℝ, 0 < ε → ∀ x : D, ∃ b ∈ P.small, b ∈ 𝓝 x ∧
      ∀ y ∈ b, dist (f y) (f x) < ε) :
    f ∈ P.simple.topologicalClosure := by
  change f ∈ closure (P.simple : Set (BFun D))
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r := ε/2
  have hr : 0 < r := half_pos hε
  obtain ⟨K,hK,out⟩ := mem_cocompact.mp (vanish (Metric.ball_mem_nhds _ hr))
  choose b hb hbx bd using patch r hr
  obtain ⟨t,_,cover⟩ := hK.elim_nhds_subcover b fun x _ => hbx x
  classical
  have approx (l : Finset D) :
      ∃ g ∈ P.simple, (∀ y ∈ ⋃ x ∈ l, b x, dist (f y) (g y) < r) ∧
        (∀ y ∉ ⋃ x ∈ l, b x, g y = 0) := by
    induction l using Finset.induction_on with
    | empty => exact ⟨_,P.simple.zero_mem,by simp,by simp⟩
    | @insert x l _ ih =>
      obtain ⟨g,hg,good,zero⟩ := ih
      let s := ⋃ i ∈ l, b i
      have hm : b x \ s ∈ P.small :=
        P.ring.sdiff_mem (hb x) (P.ring.biUnion_mem l fun i _ => hb i)
      rw [Finset.set_biUnion_insert]
      refine ⟨_,P.simple.add_mem hg (P.simple.smul_mem (f x) (P.ind_mem_simple hm)),
        ?_,?_⟩
      · intro y hy
        by_cases h : y ∈ s
        · simpa [ind_apply,h] using good y h
        · have h' : y ∈ b x := hy.resolve_right h
          simpa [ind_apply,h,h',zero y h] using bd x y h'
      · intro y hy
        have h : y ∉ s := fun h => hy (.inr h)
        have h' : y ∉ b x := fun h => hy (.inl h)
        simp [ind_apply,h',zero y h]
  obtain ⟨g,hg,good,zero⟩ := approx t
  refine ⟨g,hg,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply norm_le hr.le
  intro y
  rw [BFun.sub_apply, ← dist_eq_norm]
  by_cases h : y ∈ ⋃ x ∈ t, b x
  · exact (good y h).le
  · rw [zero y h]
    exact le_of_lt (out (show y ∈ Kᶜ from fun hy => h (cover hy)))

end OAI.NumberTheory.Langlands.Plaques
