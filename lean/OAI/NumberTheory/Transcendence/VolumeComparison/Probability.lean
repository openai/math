module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Integral.Bochner.Basic


@[expose] public section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open MeasureTheory ProbabilityTheory Filter ENNReal Set

variable {X : Type*} [MeasurableSpace X] {Y : Type*} [MeasurableSpace Y]
  {ι : Type*} {μ : Measure X} {ν : Measure Y}
  {δ ε t : ℝ} {P Q : X → Prop}

/-- High-probability bound. For use with **finite** measure (usually probability).
Failure probability ≤ δ. -/
def HP (μ : Measure X) (δ : ℝ) (P : X → Prop) : Prop :=
  μ.real {x | ¬ P x} ≤ δ

namespace HP

theorem bound (h : HP μ δ P) : μ.real {x | ¬ P x} ≤ δ := h

theorem nonneg (h : HP μ δ P) : 0 ≤ δ := measureReal_nonneg.trans h.bound

theorem weaken (h : HP μ δ P) (hδε : δ ≤ ε) : HP μ ε P := h.bound.trans hδε

section Finite
variable [IsFiniteMeasure μ]

theorem mono (h : HP μ δ P) (hPQ : ∀ x, P x → Q x) : HP μ δ Q :=
  (measureReal_mono (fun x hn ↦ mt (hPQ x) hn)).trans h.bound

theorem zero_iff : HP μ 0 P ↔ (∀ᵐ x ∂μ, P x) := by
  rw [HP, ae_iff, ← measureReal_eq_zero_iff]
  exact ⟨fun h ↦ h.antisymm measureReal_nonneg, Eq.le⟩

theorem of_ae (h : ∀ᵐ x ∂μ, P x) (hδ : 0 ≤ δ) : HP μ δ P :=
  (zero_iff.mpr h).weaken hδ

theorem of_forall (h : ∀ x, P x) (hδ : 0 ≤ δ) : HP μ δ P :=
  of_ae (.of_forall h) hδ

/-- ENNReal version for finite measures. -/
theorem enn_iff (hδ : 0 ≤ δ) : HP μ δ P ↔ μ {x | ¬ P x} ≤ ENNReal.ofReal δ := by
  rw [HP, ← ofReal_le_ofReal_iff hδ, ofReal_measureReal]

theorem enn_bound (h : HP μ δ P) : μ {x | ¬ P x} ≤ ENNReal.ofReal δ :=
  (enn_iff h.nonneg).mp h

theorem pull (h : HP μ δ P) {f : Y → X} (hf : MeasurePreserving f ν μ) :
    HP ν δ (fun y ↦ P (f y)) :=
  (toReal_mono (measure_ne_top μ _) (hf.measure_preimage_le _)).trans h.bound

end Finite

theorem and (hP : HP μ δ P) (hQ : HP μ ε Q) :
    HP μ (δ + ε) (fun x ↦ P x ∧ Q x) := by
  rw [HP, show {x | ¬ (P x ∧ Q x)} = {x | ¬ P x} ∪ {x | ¬ Q x} from
    Set.ext fun _ ↦ not_and_or]
  exact (measureReal_union_le _ _).trans (add_le_add hP.bound hQ.bound)

theorem ball (s : Finset ι) {P : ι → X → Prop} {δ : ι → ℝ}
    (h : ∀ i ∈ s, HP μ (δ i) (P i)) :
    HP μ (∑ i ∈ s, δ i) (fun x ↦ ∀ i ∈ s, P i x) := by
  rw [HP, show {x | ¬ ∀ i ∈ s, P i x} = ⋃ i ∈ s, {x | ¬ P i x} from
    Set.ext fun _ ↦ by simp]
  exact (measureReal_biUnion_finset_le s _).trans (Finset.sum_le_sum h)

theorem ball_const (s : Finset ι) {P : ι → X → Prop} (h : ∀ i ∈ s, HP μ δ (P i)) :
    HP μ (s.card * δ) (fun x ↦ ∀ i ∈ s, P i x) := by
  simpa using ball s h

theorem all [Fintype ι] {P : ι → X → Prop} {δ : ι → ℝ}
    (h : ∀ i, HP μ (δ i) (P i)) :
    HP μ (∑ i, δ i) (fun x ↦ ∀ i, P i x) := by
  simpa using ball Finset.univ (fun i _ ↦ h i)

theorem all_const [Fintype ι] {P : ι → X → Prop} (h : ∀ i, HP μ δ (P i)) :
    HP μ (Fintype.card ι * δ) (fun x ↦ ∀ i, P i x) := by
  simpa using all h

theorem and_ae [IsFiniteMeasure μ] (h : HP μ δ P) (hq : ∀ᵐ x ∂μ, Q x) :
    HP μ δ (fun x ↦ P x ∧ Q x) :=
  (h.and (zero_iff.mpr hq)).weaken (add_zero _).le

theorem mono_ae [IsFiniteMeasure μ] (h : HP μ δ P) (hpq : ∀ᵐ x ∂μ, P x → Q x) :
    HP μ δ Q :=
  (h.and_ae hpq).mono fun _ hx ↦ hx.2 hx.1

/-- Pass to an equally good measurable subevent. -/
theorem inner (h : HP μ δ P) :
    ∃ S : Set X, MeasurableSet S ∧ HP μ δ (· ∈ S) ∧ ∀ x ∈ S, P x := by
  let F := {x | ¬ P x}
  refine ⟨(toMeasurable μ F)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · change μ.real ((toMeasurable μ F)ᶜ)ᶜ ≤ δ
    rw [compl_compl, measureReal_def, measure_toMeasurable]
    exact h.bound
  · exact fun _ hx ↦ of_not_not fun hn ↦ hx (subset_toMeasurable μ F hn)

section Probability
variable [IsProbabilityMeasure μ]

theorem one : HP μ 1 P := measureReal_le_one

theorem success_iff {S : Set X} (hS : MeasurableSet S) :
    HP μ δ (· ∈ S) ↔ 1 - δ ≤ μ.real S := by
  change μ.real Sᶜ ≤ δ ↔ _
  rw [measureReal_compl hS, probReal_univ, sub_le_comm]

theorem inner_iff : HP μ δ P ↔
    ∃ S : Set X, MeasurableSet S ∧ 1 - δ ≤ μ.real S ∧ ∀ x ∈ S, P x := by
  constructor
  · intro h
    obtain ⟨S, hm, hh, hp⟩ := h.inner
    exact ⟨S, hm, (success_iff hm).mp hh, hp⟩
  · rintro ⟨S, hm, hh, hp⟩
    exact ((success_iff hm).mpr hh).mono hp

theorem «exists» (h : HP μ δ P) (hδ : δ < 1) : ∃ x, P x := by
  by_contra! hn
  have : 1 ≤ δ := by simpa [hn] using h.bound
  exact hδ.not_ge this

end Probability

theorem markov {f : X → ℝ} (hf : 0 ≤ᵐ[μ] f) (hi : Integrable f μ)
    (ht : 0 < t) (h : ∫ x, f x ∂μ ≤ δ) :
    HP μ (δ / t) (fun x ↦ f x < t) := by
  simp only [HP, not_lt, le_div_iff₀' ht]
  exact (mul_meas_ge_le_integral_of_nonneg hf hi _).trans h

variable [IsFiniteMeasure μ]

theorem markov_enn {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hδ : 0 ≤ δ)
    (ht : 0 < t) (h : ∫⁻ x, f x ∂μ ≤ ENNReal.ofReal δ) :
    HP μ (δ / t) (fun x ↦ f x < ENNReal.ofReal t) := by
  rw [enn_iff (div_nonneg hδ ht.le), ofReal_div_of_pos ht]
  simp only [not_lt]
  exact (meas_ge_le_lintegral_div hf (ofReal_pos.mpr ht).ne' ofReal_ne_top).trans
    (ENNReal.div_le_div_right h _)

/-- Conditional high probability, with high probability. -/
theorem split {κ : Kernel X Y} [IsFiniteKernel κ] {A : X × Y → Prop}
    (h : HP (μ ⊗ₘ κ) δ A) (ht : 0 < t) :
    HP μ (δ / t) (fun x ↦ HP (κ x) t (fun y ↦ A (x, y))) := by
  obtain ⟨S, hm, hh, hs⟩ := h.inner
  have step := markov_enn (μ := μ)
    (Kernel.measurable_kernel_prodMk_left (κ := κ) hm.compl).aemeasurable h.nonneg ht
    (by rw [← Measure.compProd_apply hm.compl]; exact hh.enn_bound)
  refine step.mono fun x hx ↦ ?_
  have : HP (κ x) t (fun y ↦ (x, y) ∈ S) := (enn_iff ht.le).mpr hx.le
  exact this.mono fun y ↦ hs _

theorem split_prod [IsFiniteMeasure ν] {A : X × Y → Prop}
    (h : HP (μ.prod ν) δ A) (ht : 0 < t) :
    HP μ (δ / t) (fun x ↦ HP ν t (fun y ↦ A (x, y))) := by
  rw [← Measure.compProd_const] at h
  exact h.split ht

end HP

end OAI.NumberTheory.Transcendence.VolumeComparison
