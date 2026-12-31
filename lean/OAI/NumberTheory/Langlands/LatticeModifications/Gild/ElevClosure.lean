module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Elev
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.JasperClosure

/-!
# Closure for the finite-day pose supply
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gild

open Set

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

theorem fare [HaveLocale] (g : Rise l Unit) : Fare g := by
  exact elev g Wall.jasperAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Gild
