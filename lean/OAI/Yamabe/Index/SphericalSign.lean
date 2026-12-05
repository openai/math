module

public import OAI.Yamabe.Index.FramedPositivity
public import OAI.Yamabe.RoundSphere.Spherical
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.RoundSphere.SphereTopology
import OAI.Yamabe.RoundSphere.PuncturedFrames
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.HalfSpace
import OAI.Yamabe.Manifolds.LocalContractions
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
# Gauge signature triviality on a spherical base
-/

set_option autoImplicit false

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole RoundSphere
open scoped Yamabe.NormedInstances

venue X E4
variable [Boundaryless X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- A gauge has positive sign under every sign character of the symbol symmetry group. -/
public theorem chi_gaugeAutomorphism_eq_one_of_spherical
    {B : Bundle X SpinGaugeGroup} (hs : DiffeomorphicSphere X) (hB : B.Regular ⊤)
    {u : X → SpinGaugeGroup} (hu : B.Gauge B ⊤ u) (χ : SymbolAutomorphisms B →* ℤˣ) :
    χ (gaugeAutomorphism hu) = 1 := by
  have := hs.nontrivial
  have := hs.simplyConnectedSpace
  have := HasBoundaryCharts.stronglyLocallyContractibleSpace X ⊤
  exact chi_gaugeAutomorphism_eq_one_of_frames (fun x => hs.frame_compl x hB.regularOn) hu χ

end Yamabe.Index.GaugeSign

end OAI
