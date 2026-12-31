module

public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.LubinTower

import OAI.NumberTheory.Langlands.CFT.LocalClosure
import OAI.NumberTheory.Langlands.LocalAssembly.Result

/-!
# Local reciprocity theorem (closure)
-/

public section

namespace OAI.NumberTheory.Langlands

theorem localReciprocity : LocalReciprocity := by
  exact @LocalAssembly.reciprocity CFT.localFormation

theorem lubinLaw : LubinLaw := by
  exact @LocalAssembly.lubin CFT.localFormation

namespace LocalWeil

/-- The arithmetic class map is characterized by properties of the low
definition (in particular the one-way norm test and the ord formula at
finite places). -/
theorem classCriterion_iff (K : Type) [NontriviallyNormedField K] [LocalFld K]
    (b : LocalWeil K →ₜ* Kˣ) :
    ClassCriterion K b ↔ b = classArith K := by
  have := CFT.localFormation
  exact LocalAssembly.criterion K b

end LocalWeil

end OAI.NumberTheory.Langlands
