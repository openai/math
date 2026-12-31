module

public import OAI.NumberTheory.Langlands.HilbRepCore
public import OAI.NumberTheory.Langlands.MGL.LocalDefs

/-!
# Multiplicity one for maximal-compact invariants (API)

Hilbert representations, nonarchimedean local GL. Independent of nonarchimedean
admissibility.
-/

public section

namespace OAI.NumberTheory.Langlands

class HasSphericalLine : Prop where
  line {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : ℕ} {π : HilbRep (MGL n K)} (hu : π.Unitary) (hi : π.Irred)
    {x y : π} (hx : x ∈ π.fixed (MGL.maxK n K)) (hy : y ∈ π.fixed (MGL.maxK n K))
    (hne : x ≠ 0) : ∃ c : ℂ, y = c • x

variable [HasSphericalLine]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n : ℕ}

theorem HilbDual.spherical_line (π : HilbDual (MGL n K))
    {x y : π.rep} (hx : x ∈ π.rep.fixed (MGL.maxK n K))
    (hy : y ∈ π.rep.fixed (MGL.maxK n K)) (hne : x ≠ 0) :
    ∃ c : ℂ, y = c • x :=
  HasSphericalLine.line π.unitary π.irred hx hy hne

end OAI.NumberTheory.Langlands
