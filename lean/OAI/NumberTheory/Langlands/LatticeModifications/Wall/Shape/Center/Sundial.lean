module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CurveLimit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Depth

/-!
# Mosaic stencil

The metal plate has finitely many mint poses cut into it.
A sweep around a mosaic, high on the boxes represented on the plate,
is also high on every box. Overall slope and sweep strength bounds,
and a small tolerance, are fixed before choosing the plate.

Importantly, no lower bound on the *germ* in Flicker is needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AlgebraicGeometry.Langlands

open Set Berk

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)

def Paradigm (x : C.Strings) := ∃ d > 0, x ∈ c.tube C t h d

structure Flicker (κ : ℝ) (u : C.Strings → ℝ) : Prop where
  nonneg (x) : c.Paradigm C t h x → 0 ≤ u x
  arc : ∃ b > 0, ∀ r ∈ Icc 0 b,
    ∀ {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (_ : IsCurve A) (x : C.Path A),
      x.Harbor r 0 → (∀ z, c.Paradigm C t h (x.strings z)) →
      Sampling.AW (inner F.K A) (κ*r) (fun z => u (x.strings z))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
