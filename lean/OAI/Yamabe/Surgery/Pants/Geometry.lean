module

public import OAI.Yamabe.Surgery.Pants.GeometryIdentities
public import OAI.Yamabe.Manifolds.Density.UnitFrame
import OAI.Yamabe.Surgery.Pants.GeometryMetric
import OAI.Yamabe.Surgery.Klein.HexagonIntegral
import OAI.Yamabe.Surgery.Pants.Surface
import OAI.Yamabe.Surgery.Pants.CollarTopology
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.Bundle.Bundle
public import OAI.Yamabe.Surgery.Pants.Collar

namespace OAI

/-!
# Volume computations

Volume of the pair of pants (2π), as twice the right hexagon integral.
Also cuff collars have their standard product measure.

We use change of variables from planar domains for both computations.
-/

noncomputable section
namespace Yamabe.Surgery.Pants.MetricGeometry
open Manifolds Klein Filter Topology
local notation "B" => ℝ × ℝ

open MeasureTheory Set

public def frame : (Fin 2 → ℝ) →L[ℝ] B := Density.append Density.realFrame Density.realFrame

public theorem frame_unit : Density.UnitFrame volume frame :=
  Density.UnitFrame.real.append Density.UnitFrame.real

public class VolumeFormula : Prop where
  cov (f : B → Pants) (s : Set B) (hs : IsOpen s)
      (hf : ∀ x ∈ s, SmoothAt ⊤ f x) (hi : InjOn f s) :
    ChangeOfVariables volume metric.volumeMeasure f s (fun x => metric.density 2 (f x) (diff f x ∘L frame))

private theorem den_frame (y : Pants) (L : B →L[ℝ] B) :
    metric.density 2 y (L ∘L frame) = |area y ![L (1,0), L (0,1)]| := by
  have h : (fun i => (L ∘L frame) (Pi.single i 1)) = ![L (1,0), L (0,1)] := by
    funext i
    fin_cases i <;> rfl
  rw [den_area, h]

variable [VolumeFormula]

private theorem cov_panel (b) :
    ChangeOfVariables volume metric.volumeMeasure (panel b) W (fun x => T x ^ 3 / √3) := by
  refine (VolumeFormula.cov _ _ isOpen_W (fun x => smoothAt_panel b) (injOn_panel b)).congr_weight ?_
  intro x hx
  have := T_pos (W_subset_D hx)
  dsimp only
  rw [den_frame, panelArea b x hx, Klein.area, show det (1,0) (0,1) = 1 by simp [det], mul_one]
  cases b
  · rw [ite_eq_right (by decide), one_mul, abs_of_pos (by positivity)]
  · rw [ite_eq_left rfl, neg_one_mul, abs_neg, abs_of_pos (by positivity)]

private theorem volume_wall (b) {c : ℝ} (hc : c ≠ 0) :
    metric.volumeMeasure (panel b '' (W ∩ {x | ∃ i, q i x = c})) = 0 := by
  refine (cov_panel b).image_null inter_subset_left (measure_mono_null inter_subset_right ?_)
  rw [ofPred_exists]
  exact measure_iUnion_null (fun i => HexIntegral.null i hc)

private theorem volume_side (b) :
    metric.volumeMeasure (side b ∩ core) = ENNReal.ofReal Real.pi := by
  have t : hex ⊆ W := hex_subset_half.trans half_subset_W
  have m := isCompact_hex.measurableSet
  rw [← image_hex, (cov_panel b).mass _ t m,
    ← ofReal_integral_eq_lintegral_ofReal, HexIntegral.integral_density]
  · by_contra h
    exact Real.pi_ne_zero (HexIntegral.integral_density.symm.trans (integral_undef h))
  · filter_upwards [ae_restrict_mem m] with x hx using (cov_panel b).nonneg x (t hx)

public theorem volume_core : metric.volumeMeasure core = ENNReal.ofReal (2 * Real.pi) := by
  have he : core = (side false ∩ core) ∪ (side true ∩ core) := by
    refine subset_antisymm ?_ (union_subset inter_subset_right inter_subset_right)
    intro y hy
    obtain ⟨b, hb⟩ := exists_side y
    cases b
    · exact Or.inl ⟨hb,hy⟩
    · exact Or.inr ⟨hb,hy⟩
  rw [he, measure_union₀, volume_side, volume_side, two_mul, ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le]
  · exact ((isClosed_side _).inter isClosed_core).measurableSet.nullMeasurableSet
  · refine measure_mono_null ?_ (volume_wall false (c := -1) (by norm_num))
    intro y hy
    have hw := half_subset_W y.coordinate_mem
    obtain ⟨i,hi⟩ := (side_other hy.1.1).mp hy.2.1
    have hy' := panel_pt hy.1.1
    refine ⟨y.coordinate, ⟨hw, i, (panel_edge_iff false hw i).mp ?_⟩, hy'⟩
    rwa [hy']

public theorem volume_frontier_core : metric.volumeMeasure (frontier core) = 0 := by
  refine measure_mono_null ?_ (measure_iUnion_null fun b => volume_wall b (c := 1) one_ne_zero)
  intro y hy
  obtain ⟨b,hb⟩ := exists_side y
  exact mem_iUnion.mpr ⟨b,y.coordinate,⟨half_subset_W y.coordinate_mem,mem_frontier_core.mp hy⟩,panel_pt hb⟩

private theorem cov_cuffL (i) {s : Set B} (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, |x.1| < width) (hi : InjOn (cuffL i) s) :
    ChangeOfVariables volume metric.volumeMeasure (cuffL i) s (fun _ => 1) := by
  have hc : ContinuousOn (cuffL i) s :=
    fun _ hx => (continuousAt_cuffL i (hw _ hx)).continuousWithinAt
  refine ChangeOfVariables.glue hs (hc.measurableEmbedding hs hi) measurable_const (fun _ _ => zero_le_one) ?_
  intro x hx
  obtain ⟨k,hk⟩ := (cuffL_fermiChart i (hw _ hx)).la
  have h := hk.left.and (continuousAt_fst.abs.eventually (gt_mem_nhds (hw _ hx)))
  obtain ⟨t,ht,ho,hxt⟩ := mem_nhds_iff.mp h
  have hleft : LeftInvOn k (cuffL i) t := fun _ hy => (ht hy).1
  have hf : ∀ y ∈ t, FermiChart (cuffL i) y := fun y hy => cuffL_fermiChart i (ht hy).2
  have hc' := VolumeFormula.cov _ _ ho (fun y hy => (hf y hy).la.smoothAt) hleft.injOn
  refine ⟨s ∩ t, inter_subset_left,
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxt)),
    ChangeOfVariables.mono (hc'.congr_weight ?_) inter_subset_right (hs.inter ho.measurableSet)⟩
  intro y hy
  dsimp only
  rw [den_frame, (hf y hy).area_eq]
  norm_num

public theorem volume_cuffL (i) {s : Set B} (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, |x.1| < width) (hi : InjOn (cuffL i) s) :
    metric.volumeMeasure (cuffL i '' s) = volume s := by
  rw [(cov_cuffL i hs hw hi).measure_image]
  simp

local notation "A" => AddCircle (1 : ℝ)

public theorem volume_cuff (i) {s : Set (ℝ × A)} (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, |x.1| < width) :
    metric.volumeMeasure (cuff i '' s) = volume s := by
  let wrap (x : B) : ℝ × A := (x.1, x.2)
  let lift (x : ℝ × A) : B := (x.1, (AddCircle.equivIoc (1 : ℝ) 0 x.2).val)
  let box : Set B := univ ×ˢ Ioc 0 (0 + 1)
  let t := (wrap ⁻¹' s) ∩ box
  have mp : MeasurePreserving wrap (volume.restrict box) volume := by
    rw [MeasureTheory.Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact (MeasurePreserving.id _).prod (AddCircle.measurePreserving_mk 1 0)
  have he : cuffL i '' t = cuff i '' s := by
    change ((cuff i) ∘ wrap) '' t = _
    rw [image_comp]
    congr 1
    exact subset_antisymm (image_subset_iff.mpr inter_subset_left) fun x hx => by
      have hi : wrap (lift x) = x := Prod.ext rfl AddCircle.coe_equivIoc
      exact ⟨lift x, ⟨show wrap (lift x) ∈ s by rwa [hi], trivial, Subtype.coe_prop _⟩, hi⟩
  have hb : MeasurableSet box := MeasurableSet.univ.prod measurableSet_Ioc
  have hr : LeftInvOn lift wrap box := fun x hx => Prod.ext rfl (AddCircle.equivIoc_coe_of_mem hx.2)
  rw [← he, volume_cuffL _ ((mp.measurable hs).inter hb) (fun _ hx => hw _ hx.1)]
  · rw [← Measure.restrict_apply' hb]
    exact mp.measure_preimage hs.nullMeasurableSet
  · intro x hx y hy hxy
    exact hr.injOn hx.2 hy.2 ((cuff_injective i i (hw _ hx.1) (hw _ hy.1)).mp hxy).2

end Yamabe.Surgery.Pants.MetricGeometry

end
end OAI

namespace OAI

/-!
This file finishes the proof of the metric and area identities on a pair of pants. The remaining
input is a planar-domain change of variables formula; here we plug in the
general Riemannian volume integration theorem with a product unit frame.
-/

namespace Yamabe.Surgery.Pants.MetricGeometry
open Manifolds

local instance : VolumeFormula where
  cov f s hs hf hi := by
    have ud := uniqueDiffOnLeaves_of_isOpen hs
    have hm : metric.SmoothMetricOn ⊤ (f '' s) := metric_good.smoothFiberMetricOn
    refine (Riemannian.cov_unitFrame frame_unit.finrank ud hs.measurableSet
      (fun x hx => ((hf x hx).of_le le_top).smoothWithin) hi frame_unit hm).congr_weight ?_
    intro x hx
    dsimp only
    rw [diffWithin_of_mem _ (hs.mem_nhds hx)]
    rfl

public instance geometry : Geometry where
  panelMetric := panelMetric
  panelArea := panelArea
  metric_good := metric_good
  area_smooth := area_smooth
  exists_fermiChart := exists_fermiChart
  cuffL_fermiChart := cuffL_fermiChart
  seamChart_fermiChart := seamChart_fermiChart
  metric_cuff := metric_cuff
  area_cuff := area_cuff
  metric_symm := metric_symm
  area_symm := area_symm
  den_area := den_area
  volume_core := volume_core
  volume_frontier_core := volume_frontier_core
  volume_cuff := volume_cuff
  volume_cuffL := volume_cuffL

end Yamabe.Surgery.Pants.MetricGeometry

end OAI
