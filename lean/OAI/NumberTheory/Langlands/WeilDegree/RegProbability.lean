module

public import OAI.NumberTheory.Langlands.KernelDefs
import OAI.NumberTheory.Langlands.SU2.PoissonTransform

/-!
# Mass on a finite-place slice
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

namespace WeilDegree

variable (W : Type*) [Group W] [TopologicalSpace W] [WeilDegree W]
  [MeasurableSpace W] [BorelSpace W]

instance (n : ℤ) : IsProbabilityMeasure (degHaar W n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance

instance (m : ℕ) : IsProbabilityMeasure (regSlice W m) := by
  have h : Real.exp (-(m * Real.log (q W)) / 2) ∈ Set.Icc 0 1 := by
    have : 0 < Real.log (q W) := Real.log_pos (by exact_mod_cast one_lt_q)
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
      rw [neg_div, neg_nonpos]; positivity)⟩
  have := SU2.probability_poissonMeasure h
  unfold regSlice
  infer_instance

end WeilDegree
end OAI.NumberTheory.Langlands
