module

public import OAI.NumberTheory.Langlands.Flath
import OAI.NumberTheory.Langlands.HilbRep.Flath.FlathIsotypic
import OAI.NumberTheory.Langlands.HilbRep.Flath.FlathTensor
import OAI.RepresentationTheory.Langlands.SphericalLineClosure
import OAI.NumberTheory.Langlands.HilbRep.ArchCorner
import OAI.NumberTheory.Langlands.HilbRep.NonarchCorner

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

open HilbRep HilbRep.Flath

public theorem hasFlath : HasFlath := by
  have := hasSphericalLine
  have iso {F : Type} [Field F] [NumberField F] {n : ℕ}
      (π : HilbDual (AGroup F n)) : Isotypic π := by
    apply isotypic
    intro v
    have : Nontrivial (atPlace π v) := π.irred.nontrivial
    rcases LocalFld.dichotomy v.Comp with h|h
    · exact arch_corner _
    · exact nonarch_corner (π.unitary.comp _ _)
  exact {
    data π := Flath.data (iso π)
    injective_loc := fun {_ _} => unique (iso _) (iso _)
  }

end OAI.RepresentationTheory.Langlands
