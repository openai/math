module

public import OAI.ArithmeticGeometry.Langlands.ArchKernel.Defs
public import OAI.NumberTheory.Langlands.LocalWeil.Measurable

/-!
# The archimedean kernel on the Weil group

Symmetric normalization (includes exp(−x/2)).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWeil

open _root_.MeasureTheory TimeGroup ArithmeticGeometry.Langlands.ArchKernel
open scoped ENNReal

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Positive sheet inclusion. -/
def sheet : TimeGroup Circle →ₜ* LocalWeil K :=
  (ofComplex K).comp (polar : TimeGroup Circle →ₜ* ℂˣ)

lemma sheet_apply (z) : sheet K z = ofComplex K (polar z) := rfl

@[simp] lemma ntime_sheet (z) : ntime K (sheet K z) = z.1 :=
  Multiplicative.toAdd.injective ((ntime_ofComplex K _).trans (time_polar z))

/-- Negative sheet inclusion. -/
def sheetJ (z : TimeGroup Circle) : LocalWeil K := sheet K z * j K

@[simp] lemma ntime_sheetJ (z) : ntime K (sheetJ K z) = z.1 := by simp [sheetJ]

@[fun_prop] lemma continuous_sheetJ : Continuous (sheetJ K) :=
  (sheet K).continuous.mul continuous_const

/-- The symmetric local law. -/
def archLaw : Measure (LocalWeil K) :=
  if absDegree K = 1 then
    (2 : ℝ≥0∞)⁻¹ • (plus.map (sheet K) + minus.map (sheetJ K))
  else plus.map (sheet K)

end OAI.NumberTheory.Langlands.LocalWeil
