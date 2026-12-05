module

public import OAI.Yamabe.Surgery.HardyBlockMetric
public import OAI.Yamabe.Surgery.BlockPoint.AreaData
public import OAI.Yamabe.Surgery.BlockAssembly
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Surgery.ToricCorner.PitchScale
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity

namespace OAI

/-!
# Hardy transfer hypotheses after arc-surgery
-/

@[expose] public section
namespace Yamabe.Surgery

open Set Filter Topology Manifolds

noncomputable section

variable {X E : Type} [TopologicalSpace X] [Space X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]

/-- Composite of block parametrization with a global cut bijection. -/
abbrev cutMap (ι : blockManifold ≃ X) : BlockPoint → X := ι ∘ blockMap

/-- Cutting along a wall and pinching the blocks:
* Off wall, pulls the block symplectic form up to sign (no global sign needed).
* Regular off a null wall at a single height on one side of each block,
  and avoiding also a fixed transverse band.
* Metric upper bound in terms of factorwise cusp metrics.
-/
structure HardyCutoff (ι : blockManifold ≃ X) (wall : Set X) (d : ℝ) (g : Riemannian X)
    (axis : X → Set (Alternating E ℝ 2)) (C : ℝ) : Prop where
  wall_closed : IsClosed wall
  wall_null : g.volumeMeasure wall = 0
  height_mem : d ∈ Ioo 0 Klein.width
  slit {x : BlockPoint} : x ∈ BlockPoint.core → cutMap ι x ∈ wall →
    let z := if x.block then x.coordinates.swap else x.coordinates
    z.2.depth 0 = d ∧ z.1 ∉ Pants.band 0
  la {x : BlockPoint} : x ∈ BlockPoint.core → cutMap ι x ∉ wall → LocalDiffeomorphismAt ⊤ (cutMap ι) x
  area {x : BlockPoint} : x ∈ BlockPoint.core → cutMap ι x ∉ wall →
    BlockPoint.area x ∈ Alternating.pull (diff (cutMap ι) x) '' axis (cutMap ι x)
  hardy {x : BlockPoint} : x ∈ BlockPoint.core → cutMap ι x ∉ wall →
    HardyPoint C x (Riemannian.pull (cutMap ι) g x)

/-- Pinching is only moderate (normal lengths O(e^R)) in a rectangle at
the exceptional corner. These bounds provide the two bridges (one from
each sector in this corner). -/
def ExceptionalHardyBound (ι : blockManifold ≃ X) (g : Riemannian X) (R C r : ℝ) : Prop :=
  ∀ (s : Sector), s.fan = 4 → ∀ z : CornerCoord,
    z.1.1 ∈ Ico 0 r → z.2.1 ∈ Ico 0 r →
    let G := Riemannian.pull (cutMap ι ∘ BlockPoint.sectorMap s) g z
    (ToricCorner.thin R 1) ^ 2 * G ((1,0),0) ((1,0),0) ≤ C ∧
    (ToricCorner.thin R 1) ^ 2 * G (0,(1,0)) (0,(1,0)) ≤ C

end
end Yamabe.Surgery

end

end OAI
