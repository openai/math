module

public import OAI.Yamabe.Surgery.ArcTorus.TubeParametrization
public import OAI.Yamabe.Surgery.BlockAssembly
public import OAI.Yamabe.Surgery.Seam.RotationData
public import OAI.Yamabe.Manifolds.TorusCharts

namespace OAI

/-!
The arc torus and its tubular coordinates are independent of the geometric scale.
-/

public section
noncomputable section

namespace Yamabe.Surgery.ArcTorus

open Set BlockPoint Manifolds

/-- The ear and cuff chart in A or B. Composes to a chart in blockManifold with
the same transition as `toTubeCoordinates`. The first pair gives local seam coordinates. -/
@[expose] def branch (b : Bool) (z : ChartDomain) : BlockPoint :=
  match b with
  | false => ⟨false, Pants.seamChart 0 z.1, Pants.cuff 0 z.2⟩
  | true => ⟨true, Pants.cuff 0 z.2, Pants.seamChart 0 z.1⟩

/-- Tube about the arc torus. See `tube_spec` for the coordinate formula. -/
def tube (z : Coord) : blockManifold :=
  blockMap (branch (exists_toTubeCoordinates z).choose (exists_toTubeCoordinates z).choose_spec.choose)

theorem tube_has_branch (z : Coord) :
    ∃ b y, toTubeCoordinates b y = z ∧ |y.1.2| ≤ 1 / 4 ∧ tube z = blockMap (branch b y) :=
  ⟨_, _, (exists_toTubeCoordinates z).choose_spec.choose_spec.1,
    (exists_toTubeCoordinates z).choose_spec.choose_spec.2, rfl⟩

/-- Arc torus. -/
@[expose] def coreTorus : Set blockManifold := tube '' axis

/-- Injectivity and compatibility with the local tubular charts. -/
structure TubeConditions (r : ℝ) : Prop where
  pos : 0 < r
  small : r < Klein.width
  rot : r < Seam.rotLo
  localDiffeomorphismAt_toTubeCoordinates (b : Bool) (z : ChartDomain) : LocalDiffeomorphismAt ⊤ (toTubeCoordinates b) z
  la {z : Coord} (hz : z ∈ tubeDomain r) : LocalDiffeomorphismAt ⊤ tube z
  injective : (tubeDomain r).InjOn tube

  /-- Tube formula in both blocks. Valid also on a margin around the
  closed blocks; gives equality of smooth germs. -/
  tube_toTubeCoordinates (b : Bool) {z : ChartDomain}
    (hp : |z.1.1| < r) (hu : |z.2.1| < r) (hs : |z.1.2| ≤ 1 / 4 + r) :
    tube (toTubeCoordinates b z) = blockMap (branch b z)

  /-- All preimages of a tube point at positive `u` come from the formula.
  This will locate a Hardy cut wall precisely, including its seam points. -/
  preimage {z : Coord} (hz : z ∈ tubeDomain r) (hu : 0 < z.2.1)
    {x : BlockPoint} (hx : x ∈ core) (heq : blockMap x = tube z) :
    ∃ y, branch x.block y = x ∧ toTubeCoordinates x.block y = z ∧ |y.1.2| ≤ 1 / 4
  /-- In particular the cut wall has prescribed depth, and the other
  factor stays out of the 0th band. -/
  wall {z : Coord} (hz : z ∈ tubeDomain r) (hu : 0 < z.2.1)
    {x : BlockPoint} (hx : x ∈ core) (heq : blockMap x = tube z) :
    let pair := if x.block then x.coordinates.swap else x.coordinates
    Pants.depth 0 pair.2 = z.2.1 ∧ pair.1 ∉ Pants.band 0

  /-- Separation from the exceptional corner. -/
  exc_disjoint {s : Sector} (hs : s.fan = 4)
    {z : CornerCoord} (hz : z ∈ CornerCoord.box r) :
    blockMap (sectorMap s z) ∉ tube '' tubeDomain r

  -- Exterior facts for G.

  interior {x : BlockPoint} (hx : x ∈ interior core) : blockMap x ∉ coreTorus

  face {e : Seam} (he : e.cuff ≠ 0) {x : BlockPoint} (hx : x ∈ firstSingle e) : blockMap x ∉ coreTorus

  faceA {x : BlockPoint} (hx : x ∈ secondSingle ⟨false, 0⟩) :
    blockMap x ∈ coreTorus ↔ x.coordinates.1 ∈ Pants.edge 0

  faceB {x : BlockPoint} (hx : x ∈ firstSingle ⟨true, 0⟩) :
    blockMap x ∈ coreTorus ↔ x.coordinates.2 ∈ Pants.edge 0

  sector_zero (s : Sector) : blockMap (sectorMap s 0) ∉ coreTorus

  -- ArcTorus peripheral formulas.

  /-- At t=1/4, expression in sector (2,3) (positive u quadrant if u ≥ 0). -/
  north {p u : ℝ} (hp : |p| < r) (hu : |u| < r) (θ : UnitAddCircle) :
    tube ((p, ↑(1 / 4 : ℝ)), (u, θ)) =
      blockMap (sectorMap ⟨⟨false, 2⟩, 0⟩
        ((0, ↑(1 / 2 + Pants.dev p 0 : ℝ)), (u, θ)))
  /-- Likewise in sector (0,5) (quadrant if u ≤ 0). -/
  north_other {p u : ℝ} (hp : |p| < r) (hu : |u| < r) (θ : UnitAddCircle) :
    tube ((p, ↑(1 / 4 : ℝ)), (u, θ)) =
      blockMap (sectorMap ⟨⟨false, 0⟩, 2⟩
        ((-u, θ), (0, ↑(-(1 / 2 + Pants.dev p 0) : ℝ))))

/-- Fixed tube width, chosen small to meet the tube estimates. -/
def radius : ℝ := Classical.epsilon TubeConditions

theorem radius_spec (h : ∃ r, TubeConditions r) : TubeConditions radius :=
  Classical.epsilon_spec h

abbrev zone := tubeDomain radius

end Yamabe.Surgery.ArcTorus

end

end

end OAI
