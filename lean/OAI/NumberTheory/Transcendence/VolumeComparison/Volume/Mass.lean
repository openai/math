module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.MeanEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws

/-!
# Bounds for bad mass, and convenient Markov adapters

Entirely elementary, using Mathlib and `ExactCosts.sky`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Puiseux PeriodBounds ExactCosts MeasureTheory Arith
open scoped EmbeddingLaw

namespace Tracks
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
variable {s : Set α} {obs : α → ℝ} {target cost : ℝ}

theorem markov (h : Tracks μ s obs target cost) (hs : MeasurableSet s)
    {t : ℝ} (ht : 0 < t) :
    μ.real {x | x ∈ s ∧ t ≤ |obs x - target|} ≤ cost / t := by
  apply (le_div_iff₀' ht).mpr
  have k : Integrable (fun x => |obs x - target|) (μ.restrict s) :=
    (h.integrable.sub (integrableOn_const)).abs
  refine le_trans ?_ h.bound
  have e := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) k t
  rw [Measure.real, Measure.restrict_apply' hs, Set.inter_comm] at e
  exact e

end Tracks

namespace Puiseux.GrowthBudget

variable {J K : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}
variable (s : GrowthBudget K e) (v : RPlace)
variable (lam R : ℝ) (S : J → ℝ)
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- η-budget under full law. -/
theorem integral_eta_le {σ : α → (K →+* completedAt v)}
    (hσ : MeasurePreserving σ μ (sky K v)) (hl : 0 ≤ lam) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∫ x, s.eta lam R S v (σ x) ∂μ ≤ s.delta lam R S := by
  rw [← integral_map hσ.measurable.aemeasurable, hσ.map_eq, integral_sky]
  · exact s.eta_le_delta hl hR hS
  exact (measurable_of_finite _).aestronglyMeasurable

theorem mass_large_eta {σ : α → (K →+* completedAt v)}
    (hσ : MeasurePreserving σ μ (sky K v)) (hl : 0 ≤ lam) (hR : 0 ≤ R) (hS : 0 ≤ S)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    μ.real {x | c ≤ A * s.eta lam R S v (σ x)} ≤ A * s.delta lam R S / c := by
  apply (le_div_iff₀' hc).mpr
  have k : Integrable (fun x => s.eta lam R S v (σ x)) μ :=
    (hσ.integrable_comp (measurable_of_finite
      (s.eta lam R S v)).aestronglyMeasurable).mpr Integrable.of_finite
  refine (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun x => mul_nonneg hA (s.eta_nonneg hl hR hS)) (k.const_mul A) c).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (s.integral_eta_le v lam R S hσ hl hR hS) hA

/-- Also support the strict cutoff used in the text. -/
def Fair (S : J → ℝ) (A : ℝ) (v : RPlace) (σ : K →+* completedAt v) : Prop :=
  ∀ j, A * (s.h v σ j + if v = none then 1 else 0) / S j < 1 / 2

variable {s} in
omit [Fintype J] in
theorem Fair.good {S A v σ} (h : s.Fair S A v σ) (hS : ∀ j, 0 < S j) (ha : 0 ≤ A) :
    s.Good S A v σ := by
  intro j
  have := (div_lt_iff₀ (hS j)).mp (h j)
  split at this <;> linarith

theorem mass_unfair [IsFiniteMeasure μ] {σ : α → (K →+* completedAt v)}
    (hσ : MeasurePreserving σ μ (sky K v)) (hl : 0 ≤ lam) (hR : 0 ≤ R) (hS : 0 ≤ S)
    {A : ℝ} (hA : 0 ≤ A) :
    μ.real {x | ¬ s.Fair S A v (σ x)} ≤ 2 * (A * s.delta lam R S) := by
  refine le_trans (measureReal_mono ?_) ((s.mass_large_eta v lam R S hσ hl hR hS hA
    (by norm_num : (0:ℝ) < 1 / 2)).trans (by ring_nf; exact le_rfl))
  intro x hx
  change (1:ℝ)/2 ≤ A * _
  contrapose! hx
  simp only [Set.mem_ofPred, not_not]
  intro j
  rw [mul_div_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (s.h_le_eta hl hR hS j) hA) hx

theorem mass_bad [IsFiniteMeasure μ] {σ : α → (K →+* completedAt v)}
    (hσ : MeasurePreserving σ μ (sky K v)) (hl : 0 ≤ lam) (hR : 0 ≤ R) (hS : ∀ j, 0 < S j)
    {A : ℝ} (hA : 0 ≤ A) :
    μ.real {x | ¬ s.Good S A v (σ x)} ≤ 2 * (A * s.delta lam R S) :=
  le_trans (measureReal_mono (s₂ := {x | ¬ s.Fair S A v (σ x)}) fun _ hx hy => hx (hy.good hS hA))
    (s.mass_unfair v lam R S hσ hl hR (fun j => (hS j).le) hA)

end Puiseux.GrowthBudget
end OAI.NumberTheory.Transcendence.VolumeComparison
