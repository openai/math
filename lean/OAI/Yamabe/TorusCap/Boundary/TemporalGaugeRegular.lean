module

public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeData
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.TransportDependence
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

/-!
# Temporal gauge gauges and parallel transport

All gauge statements are on the fixed closed slab. The bundle is trivial
there. Working within the slab, including all its boundary points, suffices.

* `tempGauge` depends with no loss of derivatives.
* It preserves rotations and equals identity at the seam.

These are consequences of parallel transport. The additional crucial
property of temporal gauge (killing the normal component) is treated
separately.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

noncomputable section

namespace Yamabe.TorusCap.Boundary.TemporalGauge.Construction

open Manifolds Monopole Collar Set Filter Topology

public abbrev P0 : Bundle Cyl SpinGaugeGroup := 1

variable {side : Side} {x : Cyl}

public theorem line_zero (x : Cyl) : line x 0 = (0, x.2) := by
  rw [line, zero_mul]

public theorem line_one (x : Cyl) : line x 1 = x := by
  rw [line, one_mul]

public theorem smooth_uncurry_line {n : ℕ∞} : Smooth n (Function.uncurry line) :=
  (smooth_id.snd.mul smooth_id.fst.fst).prodMk smooth_id.fst.snd

public theorem smooth_line {n : ℕ∞} (x : Cyl) : Smooth n (line x) :=
  smooth_uncurry_line.comp (smooth_const.prodMk smooth_id)

public theorem mapsTo_line (hx : x ∈ slab side) :
    MapsTo (line x) (Icc 0 1) (slab side) := by
  have hc : Convex ℝ (times side) := by cases side <;> exact convex_Icc _ _
  have hz := (seam_mem_slab side x.2).1
  intro t ht
  exact ⟨by
    simpa [line] using hc hz hx.1 (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t), mem_univ _⟩

public theorem mapsTo_uncurry_line (side : Side) :
    MapsTo (Function.uncurry line) (slab side ×ˢ Icc 0 1) (slab side) :=
  fun _ h => mapsTo_line h.1 h.2

open Bundle

variable {n : ℕ∞} {z z' : Configuration Cyl}

public theorem xo_iff_smoothOn {s : Set Cyl} : P0.SmoothConfigOn n z s ↔ SmoothOn n z s :=
  forall₂_congr fun _ _ => smoothConfigWithin_one_iff (tangentBundle_flat _)

public theorem xwParam_iff {P : Type} [TopologicalSpace P] {Z : Configuration (Param P × Cyl)}
    {U : Set (Param P × Cyl)} {q : Param P × Cyl} :
    (1 : Bundle (Param P × Cyl) SpinGaugeGroup).SmoothConfigWithin n Z U q ↔ SmoothWithin n Z U q :=
  smoothConfigWithin_one_iff (tangentBundle_flat _)

public theorem co_rot_zero : P0.rotationBundle.SmoothConnectionOn n 0 (slab side) := by
  rw [rotationBundle_one]
  exact fun _ _ => smoothConnectionWithin_one_iff.mpr smoothSectionWithin_zero

public theorem co_join (hz : P0.SmoothConfigOn n z (slab side)) :
    P0.SmoothConnectionOn n (joinConn 0 z.A) (slab side) :=
  co_rot_zero.joinConn hz.A (ud_slab _) regularOn_one

public theorem ho_tempGauge (hz : P0.SmoothConfigOn n z (slab side)) :
    P0.SmoothBundleMapOn P0 n (tempGauge z) (slab side) :=
  ((co_join hz).smoothBundleMapOn_parallelTransport (ud_slab _) regularOn_one smooth_uncurry_line.smoothOn
    (mapsTo_uncurry_line _)).inv

public theorem tempGauge_start (z : Configuration Cyl) (y : Tor3) :
    tempGauge z (0,y) = 1 := by
  rw [tempGauge, show line (0,y) = fun _ => (0,y) from
      funext fun _ => by simp [line]]
  rw [parallelTransport, parallelTransportAlong_const _ rfl, inv_one]

public theorem gaugeOn_tempGauge (hz : P0.SmoothConfigOn n z (slab side)) :
    P0.GaugeOn P0 n (tempGauge z) (slab side) := by
  refine ⟨ho_tempGauge hz, ?_⟩
  intro x hx
  have hj := (co_join hz).admissiblePath (ud_slab _) regularOn_one (smooth_line x).smoothOn
    (mapsTo_line hx)
  rw [tempGauge, map_inv, ← hj.parallelTransport_push SpinGaugeGroup.rot, push_rot_joinConn, push_one, parallelTransport, parallelTransportAlong_zero,
    inv_one]

public theorem adj_tempGauge (hz : P0.SmoothConfigOn n z (slab side)) :
    EqOn (SpinGaugeGroup.adj ∘ tempGauge z)
      (fun x => (P0.adjointGaugeBundle.parallelTransport z.A (line x))⁻¹) (slab side) := by
  intro x hx
  have hj := (co_join hz).admissiblePath (ud_slab _) regularOn_one (smooth_line x).smoothOn
    (mapsTo_line hx)
  rw [Function.comp_apply, tempGauge, map_inv, ← hj.parallelTransport_push SpinGaugeGroup.adj, push_adj_joinConn]
  rfl

end Yamabe.TorusCap.Boundary.TemporalGauge.Construction

end

end OAI
