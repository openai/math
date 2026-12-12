module

public import OAI.Yamabe.Manifolds.Model
public import OAI.Yamabe.Rn.Coordinates
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import OAI.Yamabe.RoundSphere.PuncturedTopology
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.ChartCalculus

/-!
Small chart balls in dimension four have simply connected punctured interiors.
-/

namespace OAI

namespace Yamabe.Polarization
open Manifolds Filter Set Topology

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4] [Unparameterized X] [RegularModel X ⊤]
variable [Boundaryless X]

open OpenPartialHomeomorph in
private theorem exists_punctured_chart_ball {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ e : E4 → X, e 0 = x ∧ range e ⊆ s ∧ IsOpenEmbedding e := by
  have ht : leafTarget x ∈ 𝓝 (coord x x) := Boundaryless.inside x
  have hc : LocalInverseAt ⊤ (coord x) (inverseCoord x) x :=
    ⟨smoothAt_coord_self _, (smoothOn_inverseCoord x).smoothAt ht,
      mem_of_superset (chartSource_mem x) (fun _ => inverseCoord_coord_plain),
      mem_of_superset ht (fun _ => coord_inverseCoord)⟩
  obtain ⟨c, hx, -⟩ := hc.localHomeomorphismAt
  have him := c.map_source hx
  have tn : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [ContinuousAt, c.left_inv hx] using c.symm.continuousAt him
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (c.open_target.mem_nhds him) (tn hs))
  rw [← univBall_target (c x) hr] at hsub
  let b := univBall (c x) r
  have hsrc (z) : z ∈ b.source := by simp [b]
  refine ⟨b.trans c.symm, ?_, range_subset_iff.mpr (fun z => ?_), ?_⟩
  · exact (congrArg _ (univBall_apply_zero (c x) r)).trans (c.left_inv hx)
  · exact (hsub (b.map_source (hsrc z))).2
  · exact (b.trans c.symm).isOpenEmbedding (eq_univ_of_forall fun z =>
      ⟨hsrc z, (hsub (b.map_source (hsrc z))).1⟩)

public theorem exists_small_ball {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ t ⊆ s, t ∈ 𝓝 x ∧ IsOpen t ∧ IsSimplyConnected (t ∩ {x}ᶜ) ∧
      LocallyPathConnectedSpace ↥(t ∩ {x}ᶜ) := by
  obtain ⟨e, rfl, he, heo⟩ := exists_punctured_chart_ball hs
  exact ⟨range e, he, heo.isOpen_range.mem_nhds (mem_range_self _),
    heo.isOpen_range, RoundSphere.punctured_range (by simp) heo.isEmbedding⟩

end Yamabe.Polarization

end OAI
