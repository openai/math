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
# Reference geometry on each filling

Simple connectivity and Euler characteristic identify each filling with a topological
four-sphere. Drilling the reference geometry at a sufficiently small scale
gives calibration estimates on both fillings of the common exterior.
-/

namespace OAI

noncomputable section

open Filter Yamabe.Manifolds
open scoped Topology

namespace Yamabe.Surgery

open ExceptionalCap

public theorem filling_homeomorphic (j : ℕ) :
    Nonempty (filling j ≃ₜ Yamabe.Sphere4) :=
  recognize j (Holonomy.simplyConnected_filling j)

private theorem eventually_small (r : ℝ) (hr : 0 < r) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-R) / 40 * 10 ≤ r := by
  have h : Tendsto (fun R : ℝ => Real.exp (-R) / 40 * 10) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const 40).mul_const 10
  exact h.eventually (Iic_mem_nhds hr)

/-- Deep calibration geometries, with the prescribed final filling. -/
public theorem filling_calibration (j : ℕ) : Localization.GeometricInput j (filling j) := by
  change Localization.GeometricInput j (filledManifold j)
  -- Start with reference geometry on the arc filling,
  -- available for all parameters in the indicated order.
  obtain ⟨B, hB, h⟩ := exists_reference
  refine ⟨B, hB, fun ν hν => ?_⟩
  obtain ⟨U, hU⟩ := h ν hν.1
  -- Get the constants for extending to a drilling path.
  obtain ⟨model, hmodel, C, hC, hd⟩ := Drilling.exists_drilling_geometry B ν hB U
  refine ⟨model, hmodel, C, hC, fun e he => ?_⟩
  filter_upwards [hU, hd e he.1, eventually_ge_atTop (1 : ℝ),
    eventually_small U.radius U.radius_pos, eventually_small _ arcFillingChart.pos]
    with R hr hs hR hsize hsmall
  obtain ⟨o, b, href⟩ := hr
  -- The two fillings of the common exterior are the arc filling and
  -- the specified corner filling. Apply the uniform drilling estimate.
  let P (i : ℕ) (X Y : MeasuredManifold.{0} (Rn 4)) (o : Orientation X)
      (raw : AmbientCapPoint → X) : Prop :=
    ∀ b, ReferenceGeometry o b B ν U R raw →
      ∃ s : PairedFillings, s.index = i ∧ s.Compatible ∧ s.filling .new = Y ∧
        Nonempty (Localization.GeometryPath s model B ν C R e)
  have hP : P j ArcTorus.operation.manifold (filledManifold j) o arcFillingChart.raw := by
    have : ConnectedSpace (filledManifold j) := euler_connected j
    refine Drilling.realize_pairedFillings ArcTorus.operation.manifold (filledManifold j)
      arcFillingChart.cornerChart (operation j).isMarking href.orientation (by positivity) hsmall ?_ P ?_
    · intro w hw
      exact ((href.corner 0).capped_flat href.cornerChart hR hsize w
        (hw.trans_lt (by norm_num))).2
    · intro s hok raw ht b hr
      exact ⟨s, rfl, hok, rfl, hs s hok b raw hr ht⟩
  exact hP b href

end Yamabe.Surgery

end

end OAI
