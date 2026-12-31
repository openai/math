module

public import OAI.AlgebraicGeometry.Langlands.BerkMap
public import OAI.AlgebraicGeometry.Langlands.Berk.CurveDefs
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.DimDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Capture

/-!
# Compact capture within a polydisk

Property for superharmonic tests over all curves mapping into it.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands

open Set Berk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]

structure Window (M : ℝ) (u : (A →ₐ[K] K) → ℝ) : Prop where
  bound (x) : M ≤ u x
  pull {B : Type} [NormedCommRing B] [NormedAlgebra K B]
      [IsUltrametricDist B] [CompleteSpace B] [Affinoid K B] [Nontrivial B]
    (hB : IsCurve B) (f : A →ₐ[K] B) : WPSHOn (inner K B) (fun z => -u (z.comp f))

variable (K) in
def WindowCapture : Prop :=
  ∀ {ι : Type} [Fintype ι] (M : ℝ) {a : K}, 0 < ‖a‖ → ‖a‖ < 1 →
    let D : Set (Berk (TateAlg ι K)) := {z | ∀ j, z (TateAlg.X j) ≤ ‖a‖}
    ∀ V g, ContinuousOn g D → EqOn (g ∘ pt) V (pt ⁻¹' D) →
      Capture (Window M) (pt (K:=K) ⁻¹' D) V

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
