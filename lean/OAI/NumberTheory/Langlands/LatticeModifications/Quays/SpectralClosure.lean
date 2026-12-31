module

public import OAI.AlgebraicGeometry.Langlands.Berk.Low
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.DimDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
import OAI.AlgebraicGeometry.Langlands.Berk.CurveClosure
public import OAI.AlgebraicGeometry.Langlands.Berk.SpectralComparison

/-!
# Spectral comparison suffices for classical comparison

For the MS 04 Sampling dictionary.
-/

@[expose] public section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays

open AlgebraicGeometry.Langlands

open Berk Wall

/-- Spectral comparison suffices as the comparison hypothesis at arc tests. -/
theorem low_of_spectral {G : Ground} (F : FieldOver G)
    {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid F.K A] (hA : IsCurve A)
    {x : Berk A} (hx : x ∈ Berk.inner F.K A)
    {u : (A →ₐ[F.K] F.K) → EReal}
    (hu : SpectralLow x u) : Low x u := by
  have := curvesAPI
  have := (CurvesAPI.both (k := G.k) (p := G.p) (K := F.K)
    ⟨fun _ => F.norm_constant, F.approx⟩ G.periodic).1
  exact hu.low (hA.covered hx)

end OAI.NumberTheory.Langlands.LatticeModifications.Quays
