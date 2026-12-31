module

public import OAI.NumberTheory.Langlands.MulHaar
public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The local kernel of the explicit formula

Convention as in Paper 2 §19. The measure is generally defined on the
punctured group; here extended by zero at the identity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory
open scoped NNReal ENNReal

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

open Classical in
/-- Time unit locally (one in the archimedean case). -/
def localStep : ℝ≥0 :=
  if _ : IsUltrametricDist K then
    ⟨Real.log (resCard K), (Real.log_pos (by exact_mod_cast one_lt_resCard K)).le⟩
  else 1

theorem localStep_nonarch [IsUltrametricDist K] :
    (localStep K : ℝ) = Real.log (resCard K) := by
  erw [localStep, dite_eq_left (inferInstance : IsUltrametricDist K)]
  rfl

theorem localStep_arch [ha : IsArch K] : localStep K = 1 := by
  erw [localStep, dite_eq_right (fun (_ : IsUltrametricDist K) => not_isArch K ha)]

theorem localStep_pos : 0 < localStep K := by
  rcases LocalFld.dichotomy K with h | h
  · rw [localStep_arch]
    exact zero_lt_one
  · rw [← NNReal.coe_pos, localStep_nonarch]
    exact Real.log_pos (by exact_mod_cast one_lt_resCard K)

/-- Weight against local multiplicative Haar measure.
The division at `1` gives value zero. -/
def localWeight (a : Kˣ) : ℝ≥0 :=
  localStep K * NNReal.sqrt (modulus K a) / modulus K (1 - a)

variable [MeasurableSpace K] [BorelSpace K]

/-- Measure giving the local contribution in the explicit formula away from `1`. -/
def localKernel : Measure Kˣ :=
  (mulHaar K).withDensity (fun a => localWeight K a)

end OAI.NumberTheory.Langlands
