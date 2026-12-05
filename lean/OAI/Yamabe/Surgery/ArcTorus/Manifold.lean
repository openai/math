module

public import OAI.Yamabe.Surgery.ArcTorus.Tube
public import OAI.Yamabe.Surgery.ArcTorus.TwistReplacement
public import OAI.Yamabe.Surgery.CornerFrames
public import OAI.Yamabe.Surgery.TorusSurgery.Operation
public import OAI.Yamabe.Manifolds.AtlasLocalCharts

/-! The first torus surgery replaces a tubular neighborhood of the arc torus in the glued blocks. -/

namespace OAI

/-!
# Manifold after arc surgery

We perform the arc-torus filling before any calibration.
This module gives the underlying smooth manifold `arcFilling`.
In the notation of the companion manuscript, this is `X(2,0,1)`:
we won't need any gauge theory on `blockManifold`.

Topology only. `arcFilling` is fixed, including its punctured marking from `blockManifold`
and its exceptional-corner chart. Geometric constructions on `arcFilling`
(use `OAI.Yamabe.Surgery.ArcTorus.ReferenceData`) will have additional variable parameters.
-/

public section
noncomputable section
set_option autoImplicit false

open Set Function

namespace Yamabe.Surgery

open Manifolds

namespace ArcTorus

/-- Clutching operation for the tube of fixed radius in blockManifold. -/
@[expose] def surgery : TorusSurgery blockManifold Coord := replacement radius tube

theorem surgery_good : surgery.SurgeryConditions :=
  replacement_good tube_spec.pos tube_spec.injective (fun _ => tube_spec.la)

/-- The surgery, with punctured marking `op.mark`. -/
def operation : surgery.Operation (Rn 4) := surgery_good.operate

end ArcTorus

/-- Manifold X(2,0,1). -/
abbrev arcFilling : Type := ArcTorus.operation.manifold

namespace ArcTorus

/-- Width allowed for transporting the exceptional chart to arcFilling. -/
@[expose] def cornerWidth : ℝ := min exceptionalChart.width radius

theorem oldBox {z} (hz : z ∈ CornerCoord.box cornerWidth) :
    z ∈ CornerCoord.box exceptionalChart.width :=
  let h : cornerWidth ≤ exceptionalChart.width := min_le_left ..
  ⟨hz.1.trans_le h, hz.2.trans_le h⟩

/-- Separation in blockManifold between the exceptional chart and the arc tube. -/
theorem exceptional_disjoint {z} (hz : z ∈ CornerCoord.box cornerWidth) :
    exceptionalChart z ∉ tube '' zone :=
  let h : cornerWidth ≤ radius := min_le_right ..
  tube_spec.exc_disjoint (Sector.fan_first 4) ⟨hz.1.trans_le h, hz.2.trans_le h⟩

end ArcTorus

open ArcTorus in
/-- The exceptional chart transported to arcFilling. -/
@[expose] def arcFillingChart : ExceptionalChart arcFilling where
  width := cornerWidth
  pos := lt_min exceptionalChart.pos tube_spec.pos
  map := operation.mark ∘ exceptionalChart
  la {z} hz :=
    have h : exceptionalChart z ∉ surgery.core :=
      fun he => exceptional_disjoint hz (Set.image_mono surgery_good.axis_sub he)
    (operation.isMarking.mark_localDiffeomorphismAt _ h).comp (exceptionalChart.la (oldBox hz))
  fiber hz hz' :=
    operation.mark.injective.eq_iff.trans (exceptionalChart.fiber (oldBox hz) (oldBox hz'))

end Yamabe.Surgery

end

end

end OAI
