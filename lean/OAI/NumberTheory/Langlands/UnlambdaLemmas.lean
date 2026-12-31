module

public import OAI.NumberTheory.Langlands.TimeGroup.Unlambda
public import OAI.NumberTheory.Langlands.LambdaLemmas

/-! # Unweighting contact intensity -/

public section

namespace OAI.NumberTheory.Langlands.TimeGroup

open _root_.MeasureTheory
open scoped ENNReal

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
  (μ : Measure (TimeGroup G))

theorem lambda_injective :
    Function.Injective (lambda (G := G)) :=
  (Function.LeftInverse.injective unlambda_lambda)

theorem ae_unlambda : ae (unlambda μ) = ae μ := by
  rw [← ae_lambda (unlambda μ), lambda_unlambda]

theorem unlambda_restrict {s : Set (TimeGroup G)} (hs : MeasurableSet s) :
    unlambda (μ.restrict s) = (unlambda μ).restrict s := by
  apply lambda_injective
  rw [lambda_unlambda, lambda_restrict _ hs, lambda_unlambda]

theorem unlambda_smul (c : ℝ≥0∞) : unlambda (c • μ) = c • unlambda μ := by
  apply lambda_injective
  rw [lambda_unlambda, lambda_smul, lambda_unlambda]

theorem unlambda_nsmul (n : ℕ) : unlambda (n • μ) = n • unlambda μ := by
  apply lambda_injective
  rw [lambda_unlambda, lambda_nsmul, lambda_unlambda]

theorem unlambda_time_zero {s : Set (TimeGroup G)} (hs : MeasurableSet s)
    (hz : ∀ z ∈ s, z.1 = 1) : unlambda μ s = μ s := by
  rw [unlambda, withDensity_apply _ hs]
  refine Eq.trans ?_ (setLIntegral_one s)
  exact setLIntegral_congr_fun hs (fun z h => by simp [hz z h])

variable [TopologicalSpace G] [BorelSpace G]
  [TopologicalSpace H] [BorelSpace H]

theorem _root_.OAI.NumberTheory.Langlands.FiniteOffOne.unlambda [One G] [T2Space G] {ν : Measure (TimeGroup G)}
    (h : FiniteOffOne ν) : FiniteOffOne (unlambda ν) where
  zero := withDensity_absolutelyContinuous _ _ h.zero
  lt_top {s} hs h₁ := by
    rw [← Measure.restrict_apply_self, ← unlambda_restrict _ hs.measurableSet]
    let : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.mpr (h.lt_top hs h₁).ne
    have : IsLocallyFiniteMeasure (TimeGroup.unlambda (ν.restrict s)) :=
      IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)
    exact hs.measure_lt_top

theorem unlambda_map [Monoid G] [Monoid H] (f : G →ₜ* H) :
    unlambda (μ.map (map f)) = (unlambda μ).map (map f) := by
  apply lambda_injective
  rw [lambda_unlambda, lambda_map, lambda_unlambda]

theorem unlambda_comap [Monoid G] [Monoid H] (f : H →ₜ* G) (hf : MeasurableEmbedding (map f)) :
    unlambda (μ.comap (map f)) = (unlambda μ).comap (map f) := by
  apply hf.map_injective
  rw [hf.map_comap, ← unlambda_map, hf.map_comap, unlambda_restrict μ hf.measurableSet_range]

end OAI.NumberTheory.Langlands.TimeGroup
