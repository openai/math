module

public import OAI.NumberTheory.Langlands.LocalChar.Arch
public import OAI.NumberTheory.Langlands.LocalChar.Finite
public import OAI.NumberTheory.Langlands.MerUnits.Local

/-!
# The local L-factor
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable (χ : LocalChar K)

open Classical

/-- Local L-factor as a meromorphic function. -/
def L : MerUnits :=
  if h : IsArch K then .ofShifts χ.shifts else
    letI := (LocalFld.dichotomy K).resolve_left h
    .ofRoots (resCard K) χ.roots

theorem L_arch [h : IsArch K] : χ.L = .ofShifts χ.shifts := dite_eq_left h

theorem L_finite [IsUltrametricDist K] : χ.L = .ofRoots (resCard K) χ.roots :=
  dite_eq_right (not_isArch K)

theorem ord_L_nonpos (s : ℂ) : χ.L.ord s ≤ 0 := by
  rcases LocalFld.dichotomy K with h|h
  · rw [L_arch]; exact MerUnits.ord_ofShifts_nonpos _ _
  · rw [L_finite]; exact MerUnits.ord_ofRoots_nonpos (one_lt_resCard K) _ _

theorem L_of_real [IsArch K] (h : absDegree K = 1) :
    χ.L = MerUnits.Gammaℝ.translate χ.shift := by
  rw [L_arch, shifts, ite_eq_left h, MerUnits.ofShifts_singleton]

theorem L_of_complex [IsArch K] (h : absDegree K = 2) :
    χ.L = MerUnits.Gammaℂ.translate χ.shift := by
  rw [L_arch, shifts, ite_eq_right (by omega), MerUnits.ofShifts_Gammaℂ]

end OAI.NumberTheory.Langlands.LocalChar
