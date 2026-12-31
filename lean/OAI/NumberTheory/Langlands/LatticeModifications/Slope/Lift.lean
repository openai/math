module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.API
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.DimDefs
public import OAI.AlgebraicGeometry.Langlands.Berk.CurveDefs

/-!
# Arc lift criterion (API)

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open AlgebraicGeometry.Langlands

open Berk

variable {α X Y K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {P : Pit α X Y}

/-- Local digit perturbations lift; the price pulls back to an arc-superharmonic function.
Tests needed only on curves covered by charts throughout the interior. -/
def Pit.Window.Lift (W : P.Window K) (p : Y → ℝ) : Prop :=
  ∀ y ∈ P.box W.x W.lo,
    ∀ (A : AffinoidAlg K), IsCurve A → (∀ x ∈ inner K A, ∃ c : Chart K A, x ∈ c.e.target) →
    ∀ (o : A →ₐ[K] K) (δ : α → A), (∀ i, o (δ i) = 0) →
      (∀ (z : A →ₐ[K] K) i, ‖z (δ i)‖ ≤ 1) →
    ∃ f : (A →ₐ[K] K) → Y, f o = y ∧
      (∀ z, f z ∈ W.step y (fun i => z (δ i))) ∧ WPSHOn (inner K A) (fun z => -p (f z))

def LiftLaw : Prop :=
  ∀ {α X Y K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K] {P : Pit α X Y} {W : P.Window K} {p : Y → ℝ},
    W.Lift p → W.Compared p

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
