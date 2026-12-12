module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Suspension
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-! # Reduction for pairs with marked normal crossing boundary (spec)
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open PairVertex Set

variable {K : Type} [Field K]

/-- Connected smooth affine with labelled normal crossing boundary. We ask
for the boundary condition only at the level of support. -/
structure Marked (s : K →+* ℂ) (V : PairVertex K)
    {ι : Type} (D : ι → V.X.X.IdealSheafData) : Prop where
  affine : IsAffine V.X.X
  connected : PathConnectedSpace (V.X.pt (Sp.pt s))
  snc : V.X.π.SNC D
  support : range V.i.hom = ⋃ j, ((D j).support : Set V.X.X)

/-- Existence of good suspensions. The new exceptional divisor replaces
the chosen label. -/
def SuspensionModel : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : K →+* ℂ)
    (X : SchFT K) [IsAffine X.X] [PathConnectedSpace (X.pt (Sp.pt s))]
    {ι : Type} (D : ι → X.X.IdealSheafData), X.π.SNC D →
    ∀ i : ι, ∃ (S : Suspension (X.closedImm (D i)))
      (E : ι → S.space.X.IdealSheafData),
      IsAffine S.space.X ∧ PathConnectedSpace (S.space.pt (Sp.pt s)) ∧
      S.space.π.SNC E ∧ range S.k.hom = ((E i).support : Set S.space.X)ᶜ ∧
      ∀ j ≠ i, ((E j).support : Set S.space.X) = S.q.hom ⁻¹' (D j).support

def OnMarked (s : K →+* ℂ) (P : PairVertex K → Prop) : Prop :=
  ∀ (V : PairVertex K) {ι : Type} {D : ι → V.X.X.IdealSheafData},
    Marked s V D → P V

/-- Reduction to marked pairs. -/
def MarkedReduction : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {s : K →+* ℂ} {F : Type} [Field F]
    {st : Stabilization s F} {P : PairVertex K → Prop},
    Propagates st P → OnMarked s P → ∀ V, P V

end OAI.NumberTheory.Transcendence.TopAffine
