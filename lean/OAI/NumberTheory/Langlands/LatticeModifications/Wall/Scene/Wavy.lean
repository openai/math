module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Voltage
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Clip
public import OAI.AlgebraicGeometry.Langlands.Berk.CurveDefs
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.DimDefs

/-!
# Swept potential curvature on the raw scene

Path test combining flat and meromorphic arcs. We use control with
a fixed positive pole bound and no dock length limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open Berk Sampling Set Filter Topology

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F)

variable {C} in
def Path.current {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    (x : C.Path A) (w : S.Panel → ℝ) (z : A →ₐ[F.K] F.K) : ℝ :=
  ∑ i, w i * x.voltage i z

/-- Potential with the path curvature bound. -/
structure Wavy (b : ℝ) (w : S.Panel → ℝ) (u : C.Strings → EReal) : Prop where
  bound : ∃ M : ℝ, ∀ x, ↑M ≤ u x
  curve {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      {N : ℕ} {x : C.Path A} (hA : IsCurve A) (hx : x.Harbor b N) (m : ℝ) :
    WPSHOn (inner F.K A) fun z => -clip m (u (x.strings z) - ↑(x.current w z))

/-- Reading that extends continuously along every flat affinoid family. -/
def Legible (V : C.Strings → ℝ) : Prop :=
  ∀ {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    (x : C.FlatArc A), ∃ f : Berk A → ℝ, Continuous f ∧ ∀ z, f (pt z) = V (x.strings z)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
