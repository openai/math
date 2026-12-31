module

public import OAI.NumberTheory.Langlands.Principal
public import OAI.NumberTheory.Langlands.HilbRep.SmoothTo
public import OAI.LieTheory.Langlands.Lie

/-!
# Minimal principal-series quotient interface
-/

@[expose] public section

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

/-- A form of the subrepresentation theorem in the unitary case.
Quotient here means an intertwiner with dense image. -/
class PrincipalDense : Prop where
  exists_dense {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {n : ℕ} (π : HilbRep (MGL n K)) (hu : π.Unitary) (hi : π.Irred) :
      ∃ χ, (Arch.principal χ).SmoothTo π

end OAI.RepresentationTheory.Langlands
