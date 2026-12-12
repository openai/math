module

public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.Clutching.RelativeCharge
public import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.PairedFillings.Orientation
import OAI.Yamabe.TorusCap.DiskBundleGeometry.RadialIdentities
import OAI.Yamabe.Manifolds.TorusOrientationLaws
import OAI.Yamabe.Manifolds.FiniteProducts
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import OAI.Yamabe.Clutching.FillingCharge

/-!
# Charge additivity across the torus boundary
-/

namespace OAI.Yamabe.CountTransfer

open Manifolds Monopole TorusCap Clutching

/-- On a stage, a bundle glued from common exterior and cap has
charge the sum of relative charges. -/
public theorem Compatible.add_charge {s : CountTransfer} {p : FillingSide}
    {cap : FramedBundle DiskBundle Tor3 SpinGaugeGroup} {e : FramedBundle s.exterior Tor3 SpinGaugeGroup}
    {B : Bundle (s.filling p) SpinGaugeGroup} {v : DiskBundle → SpinGaugeGroup}
    (ho : s.Compatible) (h : MarkedFillings.Fits (s.glue p) (s.rotationGluing p) cap e B v) :
    charge (s.orientation p) B.adjointGaugeBundle =
      MarkedFillings.relativeCharge s.exteriorCollar s.exteriorOrientation threeTorusOrientation e +
      MarkedFillings.relativeCharge (DiskBundle.tube (s.slope p)) DiskBundle.orient threeTorusOrientation cap := by
  rw [← ho.left_collar p, ← ho.right_collar p]
  exact h.add_charge (by simp) (by simp) (by simp) (by simp)
    (ho.glue p) ho.exterior_oriented radial_identities.regular_orientation (ho.oriented p) regular_threeTorusOrientation (ho.fillings.pos p)

end OAI.Yamabe.CountTransfer
