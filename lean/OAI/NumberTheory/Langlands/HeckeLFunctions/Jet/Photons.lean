module

public import OAI.CategoryTheory.Langlands.Prolongation.ProlongBasic

/-!
# Actuality requirement on prolongation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open CategoryTheory.Langlands.Prolongation
variable [Serre.Available.{0}] (C : Ac.{0}) [Abel C] [Measured C]

def Light : Prop :=
  ∀ Y, length C Y ≠ ⊤ → ∃ H, Nonempty (IsoA (inc C H) Y)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
