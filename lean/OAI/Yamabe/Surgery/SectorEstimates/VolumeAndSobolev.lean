module

public import OAI.Yamabe.Surgery.SectorEstimates.Block
public import OAI.Yamabe.Localization.TransitionEstimate
public import OAI.Yamabe.Surgery.HardyCut
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
public import OAI.Yamabe.Rn.Coordinates
import OAI.Yamabe.Surgery.SectorEstimates.Stretch
import OAI.Yamabe.Surgery.SectorEstimates.CoverSelection
import OAI.Yamabe.Surgery.SectorEstimates.CubeMap
import OAI.Yamabe.Monopole.AlmostKahlerVolume
import OAI.Yamabe.Surgery.BlockPoint.Area
import OAI.Yamabe.Surgery.BlockVolume.AreaVolume
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCylinder
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.Alternating.ScalarWedge
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Density.MetricMeasure

namespace OAI

/-!
# Volume and Sobolev in ramp rectangles

In a witness rectangle use the sector plot after stretching the cube
to the rectangle. Its image in X has no issue with the cut. Moreover,
volume density is known via the square of the area form. Thus we have
the box estimates.
-/

noncomputable section
namespace Yamabe.Surgery.SectorEstimates
open Manifolds Monopole Set Filter MeasureTheory
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

local notation "QSpace" => Fin 4 → ℝ
local notation "Q" => Icc (0 : Fin 4 → ℝ) 1

section Pointwise

private lemma quadratic {h : Gram (TangentFiber CornerCoord)} (c : ℝ)
    (v : TangentFiber CornerCoord) :
    h (c • v) (c • v) = h v v * c^2 := by
  rw [map_smul, map_smul, smul_apply]
  simp only [smul_eq_mul]
  ring

private lemma cost_stretch {C w y : ℝ} (hC : 1 ≤ C)
    {h : Gram (TangentFiber CornerCoord)} (hc : Costs C w y h)
    (x : QSpace) (j : Fin 4) :
    let v := diff (stretch w y) x (Pi.single j 1)
    h v v ≤ 4*C := by
  rw [congrFun (stretch_columns w y x) j]
  have hle : C ≤ 4*C := by linarith
  fin_cases j
  · change h ((2*w,0),(0,0)) ((2*w,0),(0,0)) ≤ _
    rw [show (((2*w,0),(0,0)) : TangentFiber CornerCoord) = (2*w) • ((1,0),(0,0)) by
      ext <;> simp, quadratic]
    linarith [hc.pinchedCollar]
  · exact hc.angle.trans hle
  · change h ((0,0),(3*y/2,0)) ((0,0),(3*y/2,0)) ≤ _
    rw [show (((0,0),(3*y/2,0)) : TangentFiber CornerCoord) = (3*y/2) • ((0,0),(1,0)) by
      ext <;> simp, quadratic]
    linarith [hc.trans]
  · exact hc.angle'.trans hle

private lemma area_plot (i) {p : CornerCoord} (hp : p ∈ CornerCoord.box Klein.width) :
    (BlockPoint.area (plot i p)).pull (diff (plot i) p) = productArea ProductGeometry.Cyl.area ProductGeometry.Cyl.area := by
  rcases i with ⟨s, _|_⟩
  · exact BlockPoint.area_pull_sectorMap s hp.1 hp.2
  · rw [diff_plot_true s hp, Alternating.pull_comp]
    change (((BlockPoint.area (BlockPoint.sectorMap s p.swap)).pull _).pull _) = _
    rw [BlockPoint.area_pull_sectorMap s (swap_box hp).1 (swap_box hp).2, productArea_pull_swap]

private lemma cyl (a : ℝ) : ProductGeometry.Cyl.area ![(a,0),(0,1)] = a := by
  simp [ProductGeometry.Cyl.area, Alternating.scalarWedge_one_one, ProductGeometry.Cyl.dp, ProductGeometry.Cyl.dt]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] [RegularModel X ⊤] in
private lemma den_stretch {o : Orientation X} {g : Riemannian X}
    {a : X → TwistedAlmostKahler (TangentFiber X)}
    {p : X} (hv : TwistedAlmostKahler.Valid o g a p)
    {ω} (hω : ω ∈ (a p).axis) {L : TangentFiber CornerCoord →L[ℝ] TangentFiber X}
    (harea : ω.pull L = productArea ProductGeometry.Cyl.area ProductGeometry.Cyl.area)
    {w y : ℝ} (hw : 0 < w) (hy : 0 < y) (x : QSpace) :
    Gram.density (g p) (L ∘L diff (stretch w y) x) = 3 * (w*y) := by
  rw [hv.den_eq hω]
  rw [show ∀ v, ω.scalarWedge ω v / 2 = areaVolume ω v by
    intro v; simp [areaVolume, div_eq_mul_inv]; ring]
  change |((areaVolume ω).pull L) (fun j ↦ diff (stretch w y) x (Pi.single j 1))| = _
  rw [← areaVolume_pull, harea, stretch_columns]
  change |areaVolume _ ![((2*w,0),0), ((0,1),0), (0,(3*y/2,0)), (0,(0,1))]| = _
  rw [areaVolume_productArea_apply, cyl, cyl, abs_of_pos (by positivity)]
  ring

end Pointwise

private def chart (q : BlockPoint → X) i w y := (q ∘ plot i) ∘ stretch w y

private structure CutBounds (a : X → TwistedAlmostKahler (TangentFiber X)) (q : BlockPoint → X)
    (S R : ℝ) : Prop where
  injective : InjOn q (interior BlockPoint.core)
  sa : ∀ z ∈ safeBlock S R ∩ BlockPoint.core, SmoothAt 1 q z
  area : ∀ z ∈ safeBlock S R ∩ BlockPoint.core,
    ∃ ω ∈ (a (q z)).axis, ω.pull (diff q z) = BlockPoint.area z

section Chart
variable {C S R D w y : ℝ} {o : Orientation X} {g : Riemannian X} {a : X → TwistedAlmostKahler (TangentFiber X)}
  {q : BlockPoint → X} {i : Sector × Bool}
  (hC : 1 ≤ C) (hR : 2 * ToricCorner.thin R 0.9 < Klein.width)
  (hv : ∀ p, TwistedAlmostKahler.Valid o g a p) (hc : CutBounds a q S R)
  (h : Witness C S R D (Riemannian.pull q g) i w y)
include hC hR hv hc h

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] in
private lemma chart_good : CubeMap g (chart q i w y) (3*(w*y)) (4*C) := by
  have hw := h.width_pos
  have hy := h.toSize.trans_pos
  have hp {x} (hx : x ∈ Q) := h.toSize.small hR (stretch_mem hw hy hx)
  have hsafe {x} (hx : x ∈ Q) := h.safe _ (stretch_mem hw hy hx)
  have hs {x} (hx : x ∈ Q) : SmoothAt 1 (plot i) (stretch w y x) :=
    (smoothAt_plot i (hp hx)).of_le le_top
  have hs' {x} (hx : x ∈ Q) : SmoothAt 1 (q ∘ plot i) (stretch w y x) :=
    (hc.sa _ (hsafe hx)).comp (hs hx)
  have hd {x} (hx : x ∈ Q) :
      diff (chart q i w y) x =
        (diff q (plot i (stretch w y x)) ∘L diff (plot i) (stretch w y x))
          ∘L diff (stretch w y) x := by
    rw [chart, diff_comp (hs' hx) (smoothAt_stretch ..),
      diff_comp (hc.sa _ (hsafe hx)) (hs hx)]
  constructor
  · exact fun x hx ↦ (hs' hx).comp (smoothAt_stretch ..)
  · have hi {x} (hx : x ∈ interior Q) : plot i (stretch w y x) ∈ interior BlockPoint.core :=
      plot_interior i (hp (interior_subset hx))
        (stretch_pos hw hy hx).1 (stretch_pos hw hy hx).2
    intro x hx x' hx' he
    exact stretch_injective hw hy hx hx' (injective_plot i (hp (interior_subset hx))
      (hp (interior_subset hx')) (hc.injective (hi hx) (hi hx') he))
  · intro x hx
    obtain ⟨ω,hω,he⟩ := hc.area _ (hsafe hx)
    rw [hd hx]
    exact den_stretch (hv _) hω (by rw [Alternating.pull_comp, he, area_plot i (hp hx)]) hw hy x
  · intro x hx j
    rw [hd hx]
    exact cost_stretch hC (h.cost _ (stretch_mem hw hy hx)) x j

omit [Boundaryless X] in
private lemma image_estimate (hg : Riemannian.SmoothMetric ⊤ g) [IsFiniteMeasure g.volumeMeasure] :
    BoxImageBounds (4096 * C^2) g q i w y := by
  have hw := h.width_pos
  have hy := h.toSize.trans_pos
  have hwy : 0 < w*y := mul_pos hw hy
  have hchart := chart_good hC hR hv hc h
  have he : chart q i w y '' Q = boxImage q i w y := by
    rw [chart, boxImage, image_comp, stretch_image hw hy]
  rw [BoxImageBounds, ← he]
  refine ⟨hchart.measurableSet, ?_, ?_⟩
  · rw [hchart.volume_image hg]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hwy.le
  · refine (hchart.sobolev hg (by positivity) (by linarith)).mono ?_
    field_simp
    nlinarith

end Chart

private lemma eventually_width :
    ∀ᶠ R in atTop, 2 * ToricCorner.thin R 0.9 < Klein.width := by
  exact ToricCorner.eventually_mul_thin (by norm_num) _ (by norm_num [Klein.width])

omit [Boundaryless X] in
public theorem estimate {C S : ℝ} (hC : 1 ≤ C) (hS : 100 ≤ S) :
    ∀ᶠ R in atTop, ∀ (D : ℝ) (hot : Set X) (o : Orientation X) (g : Riemannian X)
      (a : X → TwistedAlmostKahler (TangentFiber X)) (ι : blockManifold ≃ X) (wall : Set X) (d : ℝ),
      Riemannian.SmoothMetric ⊤ g →
      (∀ x, TwistedAlmostKahler.Valid o g a x) →
      HardyCutoff ι wall d g (fun x ↦ (a x).axis) C →
      ToricCorner.thin R (0.55 * S) < d →
      (∀ x ∈ hot, ∃ z, (ι ∘ blockMap) z = x ∧
        SectorBounds C S R D (Riemannian.pull (ι ∘ blockMap) g) z) →
      Yamabe.Localization.HasTransitionBounds g hot R D (2*S) 0.000001 := by
  filter_upwards [good_of_images (X := X) (K := 4096*C^2) (S := S)
      (by positivity) (by linarith), eventually_width]
    with R hgood hR D hot o g a ι wall d hg hv hcut hd hhot
  have hc : CutBounds a (ι ∘ blockMap) S R := by
    have hoff : ∀ z ∈ safeBlock S R ∩ BlockPoint.core, (ι ∘ blockMap) z ∉ wall := by
      intro z hz hwall
      obtain ⟨he,hx⟩ := hcut.slit hz.2 hwall
      rcases hz.1 with h|h|h
      · exact hx h
      · exact h (he.trans_lt hcut.height_mem.2)
      · exact not_lt.mpr h (by rw [he]; exact hd)
    exact ⟨fun _ hz _ hw he ↦ blockMap_injOn hz hw (ι.injective he),
      fun _ hz ↦ (hcut.la hz.2 (hoff _ hz)).smoothAt.of_le le_top,
      fun _ hz ↦ hcut.area hz.2 (hoff _ hz)⟩
  have := hg.isLocallyFiniteMeasure
  exact hgood C D g hot (ι ∘ blockMap) inferInstance
    (fun _ _ _ h ↦ image_estimate hC hR hv hc h hg) hhot

end Yamabe.Surgery.SectorEstimates

end
end OAI
