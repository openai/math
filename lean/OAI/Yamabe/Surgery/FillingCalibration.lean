module

public import OAI.Yamabe.Surgery.ExceptionalCap.Filling
public import OAI.Yamabe.Localization.GeometryHypotheses
public import OAI.Yamabe.FourSphere
import OAI.Yamabe.Surgery.Holonomy.Relations
import OAI.Yamabe.Surgery.EulerCharacteristic.ArcFillingConnected
import OAI.Yamabe.Surgery.ReferenceExists
import OAI.Yamabe.Surgery.Drilling.Existence
import OAI.Yamabe.Surgery.Drilling.FlatAnnulus
import OAI.Yamabe.Surgery.Drilling.CompatibleFillings

/-!
Construction of the calibrated filling. The homeomorphism and the uniform geometric estimates
give the inputs for the gauge-theoretic degree computation.
-/

namespace OAI

noncomputable section

open Filter Yamabe.Manifolds
open scoped Topology

namespace Yamabe.Surgery

open ExceptionalCap

/-- The closed manifold X(3,4,0) with the specified smooth structure.
See `OAI.Yamabe.Surgery.ExceptionalCap.Filling`. -/
@[expose] public def filling : MeasuredManifold.{0} (Rn 4) :=
  filledManifold

public instance : Boundaryless filling :=
  inferInstanceAs (Boundaryless filledManifold)

/-- The filling is simply connected and has Euler characteristic two.
Sphere recognition therefore gives a homeomorphism to the standard sphere. -/
public theorem filling_homeomorphic :
    Nonempty (filling ≃ₜ Yamabe.Sphere4) :=
  recognize Holonomy.simplyConnected_filling

private theorem eventually_small (r : ℝ) (hr : 0 < r) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-R) / 40 * 10 ≤ r := by
  have h : Tendsto (fun R : ℝ => Real.exp (-R) / 40 * 10) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const 40).mul_const 10
  exact h.eventually (Iic_mem_nhds hr)

/-- Deep calibration geometries, with the prescribed final filling. -/
public theorem filling_calibration : Localization.GeometricInput filling := by
  change Localization.GeometricInput filledManifold
  -- Start with reference geometry on the manifold obtained by arc surgery,
  -- available for all parameters in the indicated order.
  obtain ⟨B, hB, h⟩ := exists_reference
  refine ⟨B, hB, fun ν hν => ?_⟩
  obtain ⟨U, hU⟩ := h ν hν.1
  -- Get the constants for extending to a drilling path.
  obtain ⟨coreModel, hcoreModel, C, hC, hd⟩ := Drilling.exists_drilling_geometry B ν hB U
  refine ⟨coreModel, hcoreModel, C, hC, fun e he => ?_⟩
  filter_upwards [hU, hd e he.1, eventually_ge_atTop (1:ℝ),
    eventually_small U.radius U.radius_pos, eventually_small _ arcFillingChart.pos]
    with R hr hs hR hsize hsmall
  obtain ⟨o, b, href⟩ := hr
  -- Cut out a corner tube at the appropriate scale. This realizes
  -- the two fixed spaces as the paired fillings. Drilling supplies
  -- the geometry interpolating between the two fillings.
  let P (X Y : MeasuredManifold.{0} (Rn 4)) (o : Orientation X) (raw : AmbientCapPoint → X) : Prop :=
    ∀ b, ReferenceGeometry o b B ν U R raw →
      ∃ s : PairedFillings, s.Compatible ∧ s.filling .new = Y ∧
        Nonempty (Localization.GeometryPath s coreModel B ν C R e)
  have hP : P ArcTorus.operation.manifold filledManifold o arcFillingChart.raw := by
    have : ConnectedSpace filledManifold := euler_connected
    refine Drilling.stage ArcTorus.operation.manifold filledManifold arcFillingChart.cornerChart operation.isMarking href.orientation (by positivity)
      hsmall ?_ P ?_
    · intro w hw
      exact ((href.corner 0).capped_flat href.cornerChart hR hsize w
        (hw.trans_lt (by norm_num))).2
    · intro s hok raw ht b hr
      exact ⟨s, hok, rfl, hs s hok b raw hr ht⟩
  exact hP b href

end Yamabe.Surgery

end

end OAI
