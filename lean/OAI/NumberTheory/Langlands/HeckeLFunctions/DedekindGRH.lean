module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.Meromorphic.Basic
import OAI.NumberTheory.Langlands.HeckeLFunctions.DedekindZeros
import OAI.NumberTheory.Langlands.HeckeLFunctions.ZerosAndOpenStrip
import OAI.NumberTheory.Langlands.HeckeChar.GlobalUnitary

/-!
# Dedekind GRH, compact statement
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

theorem dedekindGRH (K : Type) [Field K] [NumberField K] :
    ∃ f : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
      Meromorphic f ∧ AnalyticOnNhd ℂ f {1}ᶜ ∧
      ∀ s : ℂ, s ≠ 1 → (¬∃ n : ℕ, s = -(n : ℂ)) → f s = 0 → s.re = 1/2 := by
  obtain ⟨_,h⟩ := hecke_analytic (1 : HeckeChar K)
    (HeckeChar.isUnitary_of_isOfFinOrder _ .one)
  exact ⟨(zeta K).L, fun _ => zeta.L_eq_dedekindZeta h.continuation,
    (zeta K).L.meromorphic, zeta.analytic h, fun _ => zeta.zeros h⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions
