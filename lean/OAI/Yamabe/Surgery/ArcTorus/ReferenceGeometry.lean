module

public import OAI.Yamabe.Surgery.ArcTorus.Manifold
public import OAI.Yamabe.Surgery.ArcTorus.ReferenceData
import OAI.Yamabe.Surgery.ArcTorus.Restoration
import OAI.Yamabe.Surgery.ArcTorus.TubeMetric
import OAI.Yamabe.Surgery.ArcTorus.TwistTransfer
import OAI.Yamabe.Surgery.ReferenceDescent
import OAI.Yamabe.Surgery.HardyPoint.PointIdentities
import OAI.Yamabe.Surgery.CalibrationTorsion
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.Klein.Basic
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Density.NullImages

namespace OAI

/-!
# Assembling through the Luttinger twist

From the signed block geometry after restoring the arc-band cuffs:
descend to blockManifold unsigned, twist on the restored band to get arcFilling.
We certify pinching estimates on arcFilling by the cut-wall comparison map.
-/

noncomputable section
open Filter Set Topology

namespace Yamabe.Surgery.ArcTorus.ReferenceConstruction

set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Manifolds
open scoped Yamabe.NormedInstances
open ToricCorner (thin)

/-- Inputs for transfer: the block geometry, the descended geometry on blockManifold,
and the result of the twist on arcFilling. -/
structure CalibrationTransfer (B C η S R r K : ℝ) where
  calibrations : BlockGeometry.BlockFamily
  bounds : BlockGeometry.UniformBounds B C η S R r calibrations
  old : ℝ → blockManifold → CalibrationClass (TangentFiber blockManifold)
  descends : Descends calibrations old
  old_bound (D : ℝ) (x : blockManifold) : (old D x).Bound B C
  b : ℝ → arcFilling → CalibrationClass (TangentFiber arcFilling)
  ι : blockManifold ≃ arcFilling
  W : Set blockManifold
  out : Twist.Transfer radius S R K η tube operation.mark old b ι W
  width : thin R (0.25*S) < radius
  B_one : 1 ≤ B
  C_one : 1 ≤ C
  K_one : 1 ≤ K
  S_large : 100 ≤ S
  R_pos : 0 < R

namespace CalibrationTransfer

variable {B C η S R r K : ℝ} (t : CalibrationTransfer B C η S R r K)

def d (_ : CalibrationTransfer B C η S R r K) : ℝ := thin R (0.25*S)

theorem d_pos : 0 < t.d := ToricCorner.thin_pos ..

def wall : Set arcFilling := t.ι '' t.W

theorem mem_wall {x : blockManifold} : t.ι x ∈ t.wall ↔ x ∈ t.W :=
  t.ι.injective.mem_set_image

abbrev Active (S R : ℝ) : Set blockManifold := tube '' Twist.zone radius S R

/-- Map from blocks via the cut bijection. -/
def q : BlockPoint → arcFilling := t.ι ∘ blockMap

include t in
/-- Global comparison constant amplified to absorb the twist. -/
theorem grow : C ≤ K * C := by
  simpa using mul_le_mul_of_nonneg_right t.K_one (zero_le_one.trans t.C_one)

theorem q_localDiffeomorphismAt {x} (hx : x ∈ BlockPoint.core) (hw : t.q x ∉ t.wall) :
    LocalDiffeomorphismAt ⊤ t.q x :=
  (t.out.la (t.mem_wall.not.mp hw)).comp (localDiffeomorphismAt_blockMap hx)

theorem descent (D : ℝ) {x} (hx : x ∈ BlockPoint.core) :
    CalibrationClass.pullFamily blockMap t.old D x = (t.calibrations D x).forgetSign :=
  (t.descends x hx).self_of_nhds D

/-- Express pull along q as two pulls. -/
theorem q_pullFamily (D : ℝ) {x} (hx : x ∈ BlockPoint.core) (hw : t.q x ∉ t.wall) :
    CalibrationClass.pullFamily t.q t.b D x =
      CalibrationClass.pull (diff blockMap x)
        (CalibrationClass.pullField t.ι (t.b D) (blockMap x)) := by
  have h := t.out.la (t.mem_wall.not.mp hw)
  unfold q CalibrationClass.pullFamily CalibrationClass.pullField
  rw [diff_comp (h.of_le le_top).smoothAt ((localDiffeomorphismAt_blockMap hx).of_le le_top).smoothAt, CalibrationClass.pull_comp]
  rfl

def Identical (x : blockManifold) : Prop :=
  x ∉ t.W ∧ ∀ D, CalibrationClass.pullField t.ι (t.b D) x = t.old D x

theorem outside {x} (hx : x ∉ Active S R) : t.Identical x :=
  (t.out.patch x).resolve_right (fun h => hx h.1)

theorem hot_plain {x} {D : ℝ} (h : η < (t.b D (t.ι x)).torsion.norm) : t.Identical x :=
  (t.out.patch x).resolve_right (fun hc => h.not_ge (hc.2.2 D).2)

/-- Identical points lie off wall and see unchanged twisted almost Kähler data.
Consequently in blocks too we recover the web there after the cut. -/
theorem plain {x} (hx : x ∈ BlockPoint.core) (hn : t.Identical (blockMap x)) :
    t.q x ∉ t.wall ∧
      ∀ D, CalibrationClass.pullFamily t.q t.b D x = (t.calibrations D x).forgetSign := by
  have hw : t.q x ∉ t.wall := t.mem_wall.not.mpr hn.1
  refine ⟨hw, fun D => ?_⟩
  rw [t.q_pullFamily D hx hw, hn.2]
  exact t.descent D hx

/-- Off wall, pulling back along q preserves axes. In particular
the symplectic sign lift on each block works after twist too. -/
theorem q_area (D : ℝ) {x} (hx : x ∈ BlockPoint.core) (hw : t.q x ∉ t.wall) :
    BlockPoint.area x ∈ (CalibrationClass.pullFamily t.q t.b D x).axis := by
  have eq :
      (CalibrationClass.pullFamily t.q t.b D x).axis =
      (CalibrationClass.pullFamily blockMap t.old D x).axis := by
    rw [t.q_pullFamily D hx hw, CalibrationClass.axis_pull, t.out.axis (t.mem_wall.not.mp hw) D, ← CalibrationClass.axis_pull]
    rfl
  rw [eq, t.descent D hx, ← (t.bounds.point D hx).area]
  rw [SignedCalibration.axis_forgetSign]
  exact Set.mem_insert _ _

/-- Off wall the crude Hardy cost bound persists, by metric comparison. -/
theorem q_hardy (D : ℝ) {x} (hx : x ∈ BlockPoint.core) (hw : t.q x ∉ t.wall) :
    HardyPoint (K*C) x (CalibrationClass.pullFamily t.q t.b D x).metric := by
  have h :
      HardyPoint C x (CalibrationClass.pullFamily blockMap t.old D x).metric := by
    rw [t.descent D hx, SignedCalibration.g_forgetSign]
    exact (t.bounds.point D hx).hardy
  refine h.of_le_mul (zero_le_one.trans t.K_one) fun v => ?_
  rw [t.q_pullFamily D hx hw]
  change
    (CalibrationClass.pull (diff blockMap x) _).metric v v ≤
    K * (CalibrationClass.pull (diff blockMap x) _).metric v v
  rw [CalibrationClass.g_pull, CalibrationClass.g_pull]
  exact t.out.metric (t.mem_wall.not.mp hw) D (diff blockMap x v)

include t in
theorem deep : thin R (0.55*S) < thin R (0.3*S) :=
  ToricCorner.thin_strictAnti t.R_pos (by linarith [t.S_large])

include t in
/-- Active tube occupancy excludes safe blocks. -/
theorem safe {x} (hx : x ∈ safeBlock S R ∩ BlockPoint.core) :
    blockMap x ∉ Active S R := by
  rintro ⟨z, ⟨hz, hp⟩, he⟩
  have hdepth := tube_spec.wall hz ((ToricCorner.thin_pos ..).trans_le hp.1) hx.2 he.symm
  rcases hx.1 with h | h | h
  · exact hdepth.2 h
  · apply h
    change Pants.depth 0 _ < Klein.width
    rw [hdepth.1]
    exact (le_abs_self _).trans_lt (hz.2.trans tube_spec.small)
  · rw [hdepth.1] at h
    exact t.deep.not_ge (hp.1.trans h)

/-- Wall occupancy has prescribed depth, including at joins. -/
theorem slit {x} (hx : x ∈ BlockPoint.core) (hw : t.q x ∈ t.wall) :
    let pair := if x.block then x.coordinates.swap else x.coordinates
    Pants.depth 0 pair.2 = t.d ∧ pair.1 ∉ Pants.band 0 := by
  have hW := t.mem_wall.mp hw
  rw [t.out.wall] at hW
  obtain ⟨z, ⟨hp, hd⟩, he⟩ := hW
  change z.2.1 = t.d at hd
  have hz : z ∈ tubeDomain radius :=
    ⟨hp.trans_lt (by linarith [tube_spec.pos]), by
      rw [hd, abs_of_pos t.d_pos]
      exact t.width⟩
  rw [← hd]
  exact tube_spec.wall hz (hd.symm ▸ t.d_pos) hx he.symm

theorem wall_null (g : Riemannian arcFilling) : g.volumeMeasure t.wall = 0 := by
  obtain ⟨f, A, _, hf, he⟩ := t.out.image_small
  change t.wall = _ at he
  rw [he]
  exact g.volumeMeasure_image_of_lt (by simp) (fun z hz => ((hf z hz).of_le le_top).smoothWithin)

theorem hardy_cut (D : ℝ) :
    let g := fun x => (t.b D x).metric
    HardyCutoff t.ι t.wall t.d g (fun x => (t.b D x).axis) (K * C) := by
  intro g
  exact
    { height_mem := ⟨t.d_pos, t.width.trans tube_spec.small⟩
      wall_closed := t.out.image_closed
      wall_null := t.wall_null _
      slit := t.slit
      la := t.q_localDiffeomorphismAt
      area := fun hx hw => by
        have p := t.q_area D hx hw
        rw [CalibrationClass.pullFamily, CalibrationClass.pullField, CalibrationClass.axis_pull] at p
        exact p
      hardy := fun hx hw => by
        have p := t.q_hardy D hx hw
        rw [CalibrationClass.pullFamily, CalibrationClass.pullField, CalibrationClass.g_pull] at p
        exact p }

/-- Ramp witnesses transfer unchanged. Safe block = region protected from
the twist. A hot (high torsion) point cannot have changed data.
In old block coordinates it thus comes with a ramp witness. Its rectangle
uses only safe points; hence still works after twisting. -/
theorem ramp (D : ℝ) (y : arcFilling) (hot : η < (t.b D y).torsion.norm) :
    ∃ z, t.q z = y ∧ SectorBounds (K*C) S R D (Riemannian.pull t.q (fun x => (t.b D x).metric)) z := by
  obtain ⟨u, rfl⟩ := t.ι.surjective y
  obtain ⟨z, hz, rfl⟩ := blockMap_surjective u
  refine ⟨z, rfl, ?_⟩
  obtain ⟨hw, he⟩ := t.plain hz (t.hot_plain hot)
  rcases t.bounds.sectorBounds D hz with h | h
  · exfalso
    have hq := t.q_localDiffeomorphismAt hz hw
    have hi : (diff t.q z).IsInvertible := ⟨(hq.of_le le_top).diffEquiv, rfl⟩
    rw [← SignedCalibration.torsion_forgetSign, ← he, CalibrationClass.pullFamily, CalibrationClass.pullField, CalibrationClass.torsion_pull hi] at h
    exact hot.not_ge h
  refine (h.mono t.grow).congr fun x hx => ?_
  have heq := (t.plain hx.2 (t.outside (t.safe hx))).2 D
  rw [← SignedCalibration.g_forgetSign, ← heq]
  exact CalibrationClass.g_pull ..

/-- Separation from the exceptional sectors. -/
theorem sector (D : ℝ) {s : Sector} (hs : s.fan = 4) {z : CornerCoord}
    (hp : z.1.1 ∈ Ico 0 (min r cornerWidth))
    (hq : z.2.1 ∈ Ico 0 (min r cornerWidth)) :
    let plot := t.q ∘ BlockPoint.sectorMap s
    plot z ∉ t.wall ∧
    CalibrationClass.pullFamily plot t.b D z =
      (SurfaceCalibration.prod (ProductGeometry.pinchedCollar (thin R 1) z.1.1) (ProductGeometry.pinchedCollar (thin R 1) z.2.1)).forgetSign := by
  have hrad : min r cornerWidth ≤ radius :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hz : z ∈ CornerCoord.box radius :=
    ⟨by rw [abs_of_nonneg hp.1]; exact hp.2.trans_le hrad,
      by rw [abs_of_nonneg hq.1]; exact hq.2.trans_le hrad⟩
  let x := BlockPoint.sectorMap s z
  have small : z ∈ CornerCoord.box Klein.width :=
    ⟨hz.1.trans tube_spec.small, hz.2.trans tube_spec.small⟩
  have hx : x ∈ BlockPoint.core :=
    (BlockPoint.sectorMap_mem_core s small).mpr ⟨hp.1, hq.1⟩
  have ha : blockMap x ∉ Active S R := by
    rintro ⟨u, hu, he⟩
    exact tube_spec.exc_disjoint hs hz ⟨u, hu.1, he⟩
  obtain ⟨hw, he⟩ := t.plain hx (t.outside ha)
  refine ⟨hw, ?_⟩
  have hr := t.bounds.exceptional D (z := z) hs
    ⟨hp.1, hp.2.trans_le (min_le_left ..)⟩ ⟨hq.1, hq.2.trans_le (min_le_left ..)⟩
  have hl : LocalDiffeomorphismAt ⊤ t.q (BlockPoint.sectorMap s z) := t.q_localDiffeomorphismAt hx hw
  have hm := BlockPoint.localDiffeomorphismAt_sectorMap s small
  rw [CalibrationClass.pullFamily, CalibrationClass.pullField,
    diff_comp (hl.of_le le_top).smoothAt (hm.of_le le_top).smoothAt, CalibrationClass.pull_comp, ← hr]
  change CalibrationClass.pull _ (CalibrationClass.pullFamily t.q t.b D x) = _
  rw [he, ← SignedCalibration.forgetSign_pull]
  rfl

theorem bound (D : ℝ) (y : arcFilling) : (t.b D y).Bound B (K*C) := by
  obtain ⟨x, rfl⟩ := t.ι.surjective y
  rcases t.out.patch x with h | h
  · have hi : (diff t.ι x).IsInvertible := ⟨((t.out.la h.1).of_le le_top).diffEquiv, rfl⟩
    rw [← CalibrationClass.bound_pull hi]
    change (CalibrationClass.pullField t.ι (t.b D) x).Bound _ _
    rw [h.2]
    exact (t.old_bound D x).mono_right t.grow
  exact (h.2.2 D).1.mono zero_lt_one t.B_one (t.C_one.trans t.grow)

def initialReference (t : CalibrationTransfer B C η S R r K) : InitialReference B (K*C) η S R
    (min r cornerWidth) arcFillingChart where
  geometry := t.b
  regularity := t.out.reg
  volume := t.out.vol
  bound := t.bound
  ι := t.ι
  wall := t.wall
  d := t.d
  depth := ToricCorner.thin_strictAnti t.R_pos (by linarith [t.S_large])
  hardy := t.hardy_cut
  ramp := t.ramp
  small := min_le_right ..
  exc_mark hz :=
    (t.out.outside (exceptional_disjoint (CornerCoord.box_mono (min_le_right ..) hz))).self_of_nhds
  exceptional := t.sector

end CalibrationTransfer

end Yamabe.Surgery.ArcTorus.ReferenceConstruction

namespace Yamabe.Surgery.ArcTorus

open _root_.OAI.Yamabe.Surgery.ArcTorus.ReferenceConstruction Manifolds
open ToricCorner (thin)

/-- Construct reference geometry with a uniform bound on weight and torsion. -/
public theorem exists_initialReference :
    ∃ B ≥ 1, ∀ η > 0, ∃ S ≥ 100, ∃ C ≥ 1, ∃ r > 0,
      ∀ᶠ R in atTop, Nonempty (InitialReference B C η S R r arcFillingChart) := by
  obtain ⟨B, hB, raw⟩ := exists_restored
  refine ⟨B, hB, fun η hη => ?_⟩
  obtain ⟨S, hS, C, hC, r, hr, packs⟩ := raw η hη
  obtain ⟨K, hK, twists⟩ := Twist.exists_transfer
    tube_spec.pos (by linarith : (0 : ℝ) < S) Klein.C_pos surgery_good operation.isMarking
  refine ⟨S, hS, K*C, one_le_mul_of_one_le_of_one_le hK hC, min r cornerWidth,
    lt_min hr arcFillingChart.pos, ?_⟩
  have small : ∀ᶠ R in atTop, thin R (0.25*S) < radius :=
    ToricCorner.eventually_thin (by linarith) tube_spec.pos
  filter_upwards [packs, twists η hη, eventually_gt_atTop 0, small] with R packed twist hR hw
  obtain ⟨web, hp, band⟩ := packed
  obtain ⟨old, desc, good⟩ := hp.exists_descends
  obtain ⟨b, i, W, out⟩ := twist old
    ⟨fun D x => (good D x).1, fun D x => (good D x).2.1, band.model desc⟩
  exact ⟨CalibrationTransfer.initialReference ⟨web, hp, old, desc, fun D x => (good D x).2.2,
    b, i, W, out, hw, hB, hC, hK, hS, hR⟩⟩

end Yamabe.Surgery.ArcTorus

end
end OAI
