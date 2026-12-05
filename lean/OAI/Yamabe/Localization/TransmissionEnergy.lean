module

public import OAI.Yamabe.Localization.GuardedSolutions
public import OAI.Yamabe.Localization.CylinderSurgery
public import OAI.Yamabe.CountTransfer.Sectors
public import OAI.Yamabe.TorusCap.SlopeLabels
public import OAI.Yamabe.Localization.DetectionBounds
public import OAI.Yamabe.TorusCap.DiskBundle.Orientation
import OAI.Yamabe.Localization.RelativeCharge
import OAI.Yamabe.Localization.BoundaryCharge
import OAI.Yamabe.Localization.SpinCharge
import OAI.Yamabe.TorusCap.DiskBundle.SpinCompatibility
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Gauss
import OAI.Yamabe.TorusCap.DiskBundleGeometry.RadialIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import OAI.Yamabe.TorusCap.Slope.SlopeRoots
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Localization.ModelCharge

namespace OAI

/-!
# Energy bounds for guarded pairs
-/

set_option autoImplicit false

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

open Manifolds TorusCap Monopole
open Filter Set Topology

public theorem bound_pair {A C L η : ℝ} (eff : Energy.EstimateConstants A C L η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ {s : CountTransfer} {b : HybridGeometry s.exterior} {ε d t : ℝ},
      Energy.Small η ε d t →
      Surgery s b A C ε d t →
      ∀ {e} {p : Slope} {tx φ θ h u v x y},
        s.Sector e → φ ∈ p.labels →
        BoundedSolutions s e p tx φ θ h u v ρ x y →
        s.clamp e.bundle x < 0 ∧
        Energy.EstimateHypotheses b s.exteriorOrientation s.exteriorEquation e.bundle x A C t ∧
        Energy.EnergyBounds b s.exteriorEquation e.bundle x L ε ∧
        Energy.FreePoint x ∧
        Energy.AuxiliaryHypotheses DiskBundle.orient (DiskBundle.equation p) 1 y ∧
        Energy.EnergyBounds (HybridGeometry.ordinary (DiskBundle.equation p).metric) (DiskBundle.equation p) 1 y L ε := by
  filter_upwards [eventually_good (half_pos eff.eta_pos)] with
    ρ hρ s b ε d t small surgery e p tx φ θ h u v x y sec label sol

  -- Both pieces are standard on their respective sides of the seam.
  have ok := surgery.compatible
  have rot : e.bundle.rotationBundle = s.exteriorBundle.bundle := congrArg FramedBundle.bundle sec.rot
  have ex : Boundary.Collar.CollarCompatible s.exteriorCollar e s.exteriorEquation := {
    tube := ok.exterior_collar
    bundle := sec.compatible
    validEquation := rot.symm ▸ ok.exterior_equation
    equation_on_collar := by
      rw [show e.rotationBundle = s.exteriorBundle from sec.rot]
      exact ok.exterior_product }
  have cap := DiskBundle.collar_compatible (Slope.root_labels label)
  have cover := tube_identities.covers p
  have orient := radial_identities.regular_orientation
  have pos := coframe_identities.tube_pos p

  -- Small guard plus trace conditions give boundary signs.
  have good : Flux.EnergyBoundsAt (η / 2) u v :=
    hρ p φ label θ sol.memAlcove sol.edges.test sol.edges.parameterRange
      (trace_close ex.tube (by rw [ok.width]; norm_num) ex.bundle
        sol.smoothExterior sol.edges.exteriorTrace sol.edges.exteriorSize)
      (trace_close cap.tube (by rw [DiskBundle.tube_width]; norm_num) cap.bundle
        sol.smoothCap sol.edges.capTrace sol.edges.capSize)

  -- Energy hypotheses on exterior and cap.
  have re : Energy.EstimateHypotheses b s.exteriorOrientation s.exteriorEquation e.bundle x A C t := {
    base := surgery.good
    bound := surgery.bound
    associatedEquation := rot.symm ▸ surgery.associatedEquation
    bundle := ex.bundle.regular_bundle
    config := sol.smoothExterior
    op := sol.solvesExterior
    edge := edge ok.covers sol.edges.exteriorTrace good.small }
  have guardMass : Energy.regularOrbitIntegral b s.exteriorEquation x ≤ ε := by
    have h := sol.clamp
    rw [surgery.clamp] at h
    exact sub_nonpos.mp h
  have aux : Energy.AuxiliaryHypotheses DiskBundle.orient (DiskBundle.equation p) 1 y := {
    good := cap.validEquation
    orient := coframe_identities.orient_coframe p
    ordinary := by rw [Bundle.rotationBundle_one]; exact DiskBundle.equation_ordinary p
    scalar := by
      intro z
      change 0 ≤ (Solder.metric (DiskBundle.coframe p)).scalar z
      rw [curvature_identities.scalar]
      exact mul_nonneg (by norm_num) (coordinate_identities.gauss_nonneg p _)
    bundle := cap.bundle.regular_bundle
    config := sol.smoothCap
    op := sol.solvesCap
    edge := edge cover sol.edges.capTrace good.small_cap }

  -- The input sector charge and drum label pay exactly the target.
  -- Hence ChernWeil surplus is the difference of boundary Chern-Simons
  -- charges.
  have surplus (i) : Energy.surplus s.exteriorOrientation e.bundle x DiskBundle.orient 1 y i =
      Flux.charge u i - Flux.charge v i := by
    have he := charge_identity ex.tube ok.covers ex.bundle
      ok.exterior_oriented ok.positive_exterior_collar sol.smoothExterior sol.edges.exteriorTrace i
    have hc := charge_identity cap.tube cover cap.bundle
      orient pos sol.smoothCap sol.edges.capTrace i
    rw [sec.charge, ok.side, Side.boundarySign, one_mul] at he
    rw [ChernWeil.relativeCharge_zero label, Pi.zero_apply, mul_zero, add_zero,
      DiskBundle.tube_side, Side.boundarySign, neg_one_mul] at hc
    unfold Energy.surplus Energy.volumeTarget
    rw [add_right_comm, he, sub_eq_add_neg]
    exact congrArg (_ + ·) hc

  -- The surplus absorbs any adverse boundary term.
  have posSurplus (i) : 0 ≤ Energy.surplus s.exteriorOrientation e.bundle x DiskBundle.orient 1 y i := by
    rw [surplus]
    exact sub_nonneg.mpr (good.charge_le i)
  have heat : Energy.heatFlux s.exteriorEquation x + Energy.heatFlux (DiskBundle.equation p) y ≤
      η * ∑ i, Energy.surplus s.exteriorOrientation e.bundle x DiskBundle.orient 1 y i := by
    unfold Energy.heatFlux
    rw [spin_identity ex sol.smoothExterior sol.solvesExterior sol.edges.exteriorTrace ok.covers ok.exterior_oriented ok.positive_exterior_collar,
      spin_identity cap sol.smoothCap sol.solvesCap sol.edges.capTrace cover orient pos]
    simp only [ok.side, DiskBundle.tube_side, Side.boundarySign, surplus]
    linarith only [good.spin_le]

  obtain ⟨fe, free, fc, _⟩ :=
    eff.pair small surgery.strong re aux guardMass posSurplus heat
  refine ⟨?_, re, fe, free, aux, fc⟩
  rw [surgery.clamp]
  exact sub_neg.mpr (fe.clamp.trans_lt (half_lt_self small.scale.1))

end Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

end OAI

namespace OAI

/-!
# Energy bounds for guarded pairs
-/

set_option autoImplicit false

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Localization.Seam.ChernWeil

open Manifolds TorusCap Monopole
open Filter Set Topology

public theorem bound_pair {A C L η : ℝ} (eff : Energy.EstimateConstants A C L η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ {s : CountTransfer} {b : HybridGeometry s.exterior} {ε d t : ℝ},
      Energy.Small η ε d t →
      Surgery s b A C ε d t →
      ∀ {e} {p : Slope} {tx φ θ h u v x y},
        s.Sector e → φ ∈ p.labels →
        BoundedSolutions s e p tx φ θ h u v ρ x y →
        s.clamp e.bundle x < 0 ∧
        Energy.EstimateHypotheses b s.exteriorOrientation s.exteriorEquation e.bundle x A C t ∧
        Energy.EnergyBounds b s.exteriorEquation e.bundle x L ε ∧
        Energy.FreePoint x ∧
        Energy.AuxiliaryHypotheses DiskBundle.orient (DiskBundle.equation p) 1 y ∧
        Energy.EnergyBounds (HybridGeometry.ordinary (DiskBundle.equation p).metric) (DiskBundle.equation p) 1 y L ε :=
  (ChargeEstimates.bound_pair eff)

end Yamabe.Localization.Seam.ChernWeil

end OAI
