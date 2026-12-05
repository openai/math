module

public import OAI.Yamabe.Surgery.ArcTorus.Tube
public import OAI.Yamabe.Surgery.ArcTorus.RestorationBand
public import OAI.Yamabe.Surgery.ArcTorus.TwistTransferData
public import OAI.Yamabe.Surgery.ReferenceDescentData
import OAI.Yamabe.Surgery.ArcTorus.ChartDifferential
import OAI.Yamabe.Surgery.Pants.Collar
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.ProductGeometry.SurfacePants
import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCollar
import OAI.Yamabe.Surgery.CoframePairIdentities
import OAI.Yamabe.Surgery.CoframeLineIdentities
import OAI.Yamabe.Surgery.CalibrationPoint

namespace OAI

/-!
Identification of the metric on the arc tube. Pull the claimed equality
through the parametrization toTubeCoordinates on each half; sufficient as that is
a local diffeomorphism. Use the commutative diagram

    chart domain --toTubeCoordinates--> Coord
     |                 |
    trunk             tube
     |                 |
     v                 v
     collar product ---> Block --> blockManifold

on a neighborhood of each computation point. Along the bottom we know
the geometry by descent from blockManifold followed by PostBand. This leaves a
direct product computation in Fermi charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Surgery.ArcTorus.TubeCharts

open Filter Topology Manifolds BlockPoint ProductGeometry
open scoped Yamabe.NormedInstances

section
local notation "P" => ℝ × ℝ

private def collarAndSeam (z : ChartDomain) : CollarProduct := (z.2, Pants.seamChart 0 z.1)

private lemma saCollarAndSeamChart {z : ChartDomain} (hz : z.1 ∈ Pants.seamDomain) :
    SmoothAt 1 collarAndSeam z :=
  smoothAt_snd.prodMk (((Pants.seamChart_invLocalDiffeomorphismAt 0 hz).smoothAt.of_le le_top).comp smoothAt_fst)

private lemma diffCollarAndSeamChart {z : ChartDomain} (hz : z.1 ∈ Pants.seamDomain) :
    diff collarAndSeam z =
    (ContinuousLinearEquiv.prodComm ℝ P P).toContinuousLinearMap ∘L
      ((diff (Pants.seamChart 0) z.1).prodMap (ContinuousLinearMap.id ℝ P)) := by
  have h : SmoothAt 1 (Pants.seamChart 0) z.1 := (Pants.seamChart_invLocalDiffeomorphismAt 0 hz).smoothAt.of_le le_top
  change diff (fun z => (z.2, (Pants.seamChart 0 ∘ Prod.fst) z)) z = _
  rw [diff_prodMk smoothAt_snd (h.comp smoothAt_fst), diff_comp h smoothAt_fst,
    diff_prod1, diff_prod2]
  rfl

private abbrev joint (z : ChartDomain) : CalibrationClass (P × P) :=
  ((hyper Klein.C z.1.1).prod (cusp z.2.1)).forgetSign

private lemma pullCollarAndSeamChart {z : ChartDomain} (hz : z.1 ∈ Pants.seamDomain) :
    CalibrationClass.pull (diff collarAndSeam z)
      ((cusp (collarAndSeam z).1.1).prod (pantsHyper (collarAndSeam z).2)).forgetSign = joint z := by
  rw [← SignedCalibration.forgetSign_pull, diffCollarAndSeamChart hz, SignedCalibration.pull_comp,
      SurfaceCalibration.pull_prod_swap, SurfaceCalibration.pull_prodMap, SurfaceCalibration.pull_id]
  dsimp only [collarAndSeam]
  rw [pantsHyper_seamChart _ hz]

private lemma pullToTubeCoordinates (b : Bool) (z : ChartDomain) :
    CalibrationClass.pull (diff (toTubeCoordinates b) z) (Twist.base Klein.C (toTubeCoordinates b z)) = joint z := by
  rw [Twist.base, ← SignedCalibration.forgetSign_pull, diffToTubeCoordinates, SurfaceCalibration.pull_prodMap,
    SurfaceCalibration.pull_id]
  cases b
  · rw [ite_eq_right Bool.false_ne_true, SurfaceCalibration.pull_id]
    rfl
  · rw [ite_eq_left rfl]
    dsimp only [toTubeCoordinates]
    rw [hyper_symm _ (σ := 1) (Or.inl rfl)
        (L := -ContinuousLinearMap.id ℝ P) (by intro v; ext <;> simp), SurfaceCalibration.signed_one]

private lemma commutePoint (b : Bool) {z : ChartDomain}
    (hz : toTubeCoordinates b z ∈ zone) (hs : |z.1.2| ≤ 1/4) :
    tube ∘ toTubeCoordinates b =ᶠ[𝓝 z] blockMap ∘ xMap b ∘ collarAndSeam := by
  obtain ⟨hp, hu⟩ := (toTubeCoordinates_tubeDomain b z).mp hz
  filter_upwards [
    continuous_fst.fst.abs.continuousAt.eventually (gt_mem_nhds hp),
    continuous_snd.fst.abs.continuousAt.eventually (gt_mem_nhds hu),
    continuous_fst.snd.abs.continuousAt.eventually
      (gt_mem_nhds (hs.trans_lt (lt_add_of_pos_right _ tube_spec.pos)))]
    with y hp hu hs
  have hs : |y.1.2| < 1/4 + radius := hs
  rw [Function.comp_apply, tube_spec.tube_toTubeCoordinates _ hp hu hs.le]
  cases b <;> rfl

private lemma pullBridge (b : Bool) {z : ChartDomain}
    (hz : toTubeCoordinates b z ∈ zone) (hs : |z.1.2| ≤ 1/4)
    (hd : z.1 ∈ Pants.seamDomain) (hc : xMap b (collarAndSeam z) ∈ core)
    (u : blockManifold → CalibrationClass (TangentFiber blockManifold)) :
    CalibrationClass.pull (diff (toTubeCoordinates b) z) (CalibrationClass.pullField tube u (toTubeCoordinates b z)) =
      CalibrationClass.pull (diff collarAndSeam z) (CalibrationClass.pull (diff (xMap b) (collarAndSeam z))
        (CalibrationClass.pullField blockMap u (xMap b (collarAndSeam z)))) := by
  have huw : |(collarAndSeam z).1.1| < Klein.width :=
    ((toTubeCoordinates_tubeDomain b z).mp hz).2.trans tube_spec.small
  have hsx : SmoothAt 1 (xMap b) (collarAndSeam z) := by
    cases b
    · exact (localDiffeomorphismAt_secondMap _ huw).smoothAt.of_le le_top
    · exact (localDiffeomorphismAt_firstMap _ huw).smoothAt.of_le le_top
  have hsm : SmoothAt 1 blockMap ((xMap b ∘ collarAndSeam) z) := (localDiffeomorphismAt_blockMap hc).smoothAt.of_le le_top
  have he := commutePoint b hz hs
  have he' : tube (toTubeCoordinates b z) = blockMap (xMap b (collarAndSeam z)) := he.eq_of_nhds
  unfold CalibrationClass.pullField
  rw [he', ← CalibrationClass.pull_comp,
      ← diff_comp ((tube_spec.la hz).smoothAt.of_le le_top) ((laToTubeCoordinates _ _).smoothAt.of_le le_top),
      diff_congr he, diff_comp hsm (hsx.comp (saCollarAndSeamChart hd)), diff_comp hsx (saCollarAndSeamChart hd),
      CalibrationClass.pull_comp, CalibrationClass.pull_comp]
  rfl

end

end Yamabe.Surgery.ArcTorus.TubeCharts

namespace Yamabe.Surgery.ArcTorus

open TubeCharts Manifolds Filter Topology BlockPoint ProductGeometry
open scoped Yamabe.NormedInstances

/-- On the tube, the descended calibration agrees with the model of the twist. -/
public theorem PostBand.model
    {S R : ℝ} {w : ℝ → BlockPoint → SignedCalibration (TangentFiber BlockPoint)} {v : ℝ → blockManifold → CalibrationClass (TangentFiber blockManifold)}
    (h : PostBand S R w) (hv : Descends w v) (D : ℝ) :
    Set.EqOn (CalibrationClass.pullField tube (v D)) (Twist.base Klein.C) (Twist.zone radius S R) := by
  intro x hx
  obtain ⟨b, z, rfl, hs⟩ := exists_toTubeCoordinates x
  obtain ⟨hp, hu⟩ := (toTubeCoordinates_tubeDomain b z).mp hx.1
  have hz : (collarAndSeam z).1.1 ∈ plateau S R := by
    simpa only [toTubeCoordinates_snd, collarAndSeam, plateau] using hx.2
  have huz := (ToricCorner.thin_pos _ _).trans_le hz.1
  have huw : |(collarAndSeam z).1.1| < Klein.width := hu.trans tube_spec.small
  have hd := Pants.mem_seamDomain (hp.trans tube_spec.small) hs
  have hdc : (collarAndSeam z).2 ∈ Pants.core := (Pants.seamChart_core 0 hd).mpr hs
  have hdb : (collarAndSeam z).2 ∉ Pants.band 0 :=
    Set.disjoint_left.mp (Pants.seamCollar_disjoint_band 0) (Pants.seamChart_mem_seamCollar 0 hd)
  have hc : xMap b (collarAndSeam z) ∈ core := by
    cases b
    · exact (secondMap_mem_core _ huw).mpr ⟨huz.le, hdc⟩
    · exact (firstMap_mem_core _ huw).mpr ⟨huz.le, hdc⟩
  have he : CalibrationClass.pullField blockMap (v D) (xMap b (collarAndSeam z)) = _ :=
    (hv _ hc).self_of_nhds D
  apply CalibrationClass.pull_injective (toTubeCoordinatesInvertible b z)
  rw [pullToTubeCoordinates, pullBridge b hx.1 hs hd hc, he,
    ← SignedCalibration.forgetSign_pull (L := diff (xMap b) _), h D b _ hz hdc hdb, pullCollarAndSeamChart hd]

end Yamabe.Surgery.ArcTorus

end
end OAI
