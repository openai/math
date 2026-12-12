module

public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs

/-! # Weak Lefschetz with boundary (spec)
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.WeakLefschetz

open Betti

variable {S : Scheme.{0}}

/-- Relative cohomology vanishes against a closed subscheme. -/
def ZeroAt (s : S.pt ℂ) (R : Type) [CommRing R] (n : ℤ)
    (X : SFT S) (I : X.X.IdealSheafData) : Prop :=
  Subsingleton (relCohom R ((X.closedImm I).an s) n)

/-- Weak Lefschetz: slice transverse to a boundary.

On a proper smooth X we have an SNC divisor with distinguished label i
whose complement is affine. Then on U (complement of all the other
labels), restriction to i is iso below degree d−1 and injective there,
where d is the dimension. -/
def Boundary : Prop :=
  ∀ {K : Type} [Field K] (s : K →+* ℂ)
    {X U : SchFT K} [IsProper X.π]
    {ι : Type} {D : ι → X.X.IdealSheafData}, X.π.SNC D →
    ∀ (i : ι), IsAffineOpen (D i).support.compl →
    ∀ (d : ℕ), (∀ x, X.π.rdim x = d) →
    ∀ (u : U ⟶ X) [IsOpenImmersion u.hom],
    (∀ x, x ∈ Set.range u.hom ↔ ∀ j ≠ i, x ∉ (D j).support) →
    ∀ n : ℤ, n < d → ZeroAt (Sp.pt s) ℚ n U ((D i).comap u.hom)

end OAI.NumberTheory.Transcendence.WeakLefschetz
