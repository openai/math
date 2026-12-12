module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Comparison
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.FiberExactness

/-!
# Fiber exactness over countable algebraically closed fields

For a smooth affine base with Betti stiffness, the criterion asks
for the exact étale germ at every complex point after finite type
base change.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory AlgebraicGeometry Cell Arch

def GeometricFiberExactness : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] [Countable K]
    {S : Scheme.{0}} [IsAffine S] (p : S ⟶ Sp K) [Smooth p]
    (A : Cell (SFT S)) (_ : BettiStiff A)
    {T : Scheme.{0}} (u : T ⟶ S) [IsSFT u]
    {B : Cell (SFT T)} {f : Along B A u} (_ : f.IsCart)
    (m : ℕ) [NeZero m] (i : ℤ) (x : T.pt ℂ),
    FiberExactness B m i (toGeomPt x)

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
