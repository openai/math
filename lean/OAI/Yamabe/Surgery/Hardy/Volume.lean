module

public import OAI.Yamabe.Surgery.Hardy.TransferGeometry
import OAI.Yamabe.Surgery.Pants.Geometry
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.BlockVolume.AreaVolume
import OAI.Yamabe.Monopole.AlmostKahlerVolume
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Gram.Gram
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
import OAI.Yamabe.Manifolds.Density.Product
import OAI.Yamabe.Manifolds.Density.NullImages
import OAI.Yamabe.Manifolds.Bundle.Bundle

namespace OAI

/-!
# Volume decomposition

Pull the metric volume back to the two blocks. The metric has block
area as a local almost Kähler form, so its volume is exactly product
volume. There are two measure issues to check: the missing slit has
zero mass in the model volume, and the image of the faces has zero
mass in the target volume.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.Surgery.Hardy

open Set Filter Topology MeasureTheory
open Manifolds Monopole
open scoped Yamabe.NormedInstances

abbrev productMetric : Riemannian (Pants × Pants) :=
  Pants.metric.cross Pants.metric

local notation "V" => ℝ × ℝ

theorem dim2 : Module.finrank ℝ V = 2 := by simp
theorem dim4 : Module.finrank ℝ (V × V) = 4 := by simp

theorem den_pair (x : Pants) (e : (Fin 2 → ℝ) →L[ℝ] V) :
    Gram.density (Pants.metric x) e =
      |Pants.area x ![Density.col e 0,Density.col e 1]| := by
  have he : ![Density.col e 0,Density.col e 1] = Density.col e := by
    funext i; fin_cases i <;> rfl
  rw [he]
  exact Pants.den_area x e

open Density in
/-- The block density is evaluation of half-area-square on appended frames. -/
theorem den_append (b : Bool) (z : Pants × Pants) (e f : (Fin 2 → ℝ) →L[ℝ] V) :
    Gram.density (productMetric z) (append e f) =
      |areaVolume (BlockPoint.area (BlockPoint.mk b z)) (col (append e f))| := by
  have hc : col (append e f) =
      ![(col e 0,0), (col e 1,0), (0,col f 0), (0,col f 1)] := by
    rw [col_append]
    funext i; fin_cases i <;> rfl
  change Gram.density (Gram.cross (Pants.metric z.1) (Pants.metric z.2)) _ = _
  rw [Gram.density_cross _ _ _ _ (Pants.metric_good.isGram z.1), den_pair, den_pair,
    BlockPoint.area_eq, hc, areaVolume_productArea_apply, abs_mul]

theorem measure_product :
    μ.prod μ = productMetric.volumeMeasure.restrict (Pants.core ×ˢ Pants.core) := by
  have : μ = Pants.metric.volumeMeasure.restrict Pants.core :=
    Measure.restrict_congr_set (interior_ae_eq_of_null_frontier Pants.volume_frontier_core)
  have hfin := Pants.metric_good.isLocallyFiniteMeasure
  have hv : productMetric.volumeMeasure = Pants.metric.volumeMeasure.prod Pants.metric.volumeMeasure :=
    Riemannian.volumeMeasure_cross Pants.metric_good Pants.metric_good
  rw [this, Measure.prod_restrict, hv]

venues X E
variable [Boundaryless X] [CompactSpace X]
namespace TransferGeometry

variable (c : TransferGeometry X)

/-- The two parametrizations in basic block order. -/
abbrev chart (b : Bool) : Pants × Pants → X := c.q ∘ BlockPoint.mk b

/-- Their open, injective parts. -/
def U (b : Bool) : Set (Pants × Pants) := BlockPoint.mk b ⁻¹' interior c.domain

section

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X]

theorem isOpen_U (b : Bool) : IsOpen (c.U b) :=
  isOpen_interior.preimage (BlockPoint.continuous_mk b)

theorem ae_U (b : Bool) : ∀ᵐ z ∂μ.prod μ, z ∈ c.U b := by
  filter_upwards [(mp_order μ b).quasiMeasurePreserving.ae (c.ae_inc b)] with z hz
  cases b <;> exact hz

theorem measure_U (b : Bool) : productMetric.volumeMeasure.restrict (c.U b) = μ.prod μ := by
  have h : c.U b ⊆ Pants.core ×ˢ Pants.core :=
    fun z hz ↦ (show BlockPoint.mk b z ∈ c.domain from interior_subset hz).1
  rw [← Measure.restrict_restrict_of_subset h, ← measure_product]
  exact Measure.restrict_eq_self_of_ae_mem (c.ae_U b)

theorem chart_localDiffeomorphismAt {b : Bool} {z : Pants × Pants}
    (hz : BlockPoint.mk b z ∈ c.domain) :
    LocalDiffeomorphismAt ⊤ (c.chart b) z :=
  (c.localDiffeomorphismAt hz).comp (BlockPoint.localDiffeomorphismAt_mk b z)

theorem chart_eq {b b' : Bool} {z z' : Pants × Pants}
    (hz : z ∈ c.U b) (hz' : z' ∈ c.U b') (he : c.chart b z = c.chart b' z') :
    b = b' ∧ z = z' :=
  BlockPoint.mk.inj (blockMap_injOn (c.interior_core hz) (c.interior_core hz') (c.ι.injective he))

end

include c in
omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem dim : Module.finrank ℝ E = 4 := by
  have : NeZero (μ.prod μ) := by
    constructor
    intro h
    have := congrArg (fun ν ↦ ν univ) h
    rw [← univ_prod_univ, Measure.prod_prod, μ_univ, Measure.coe_zero, Pi.zero_apply] at this
    exact (by positivity : 0 < (ENNReal.ofReal (2 * Real.pi)) *
      ENNReal.ofReal (2 * Real.pi)).ne' this
  obtain ⟨z,hz⟩ := (c.ae_U false).exists
  exact (((c.chart_localDiffeomorphismAt (interior_subset hz)).of_le le_top).diffEquiv
    |>.toLinearEquiv.finrank_eq.symm).trans dim4

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem diff_chart {b : Bool} {z : Pants × Pants} (hz : z ∈ c.U b) :
    diffWithin (c.chart b) (c.U b) z = diff c.q (BlockPoint.mk b z) := by
  rw [diffWithin_of_mem _ ((c.isOpen_U b).mem_nhds hz), chart,
    diff_comp ((c.localDiffeomorphismAt (interior_subset hz)).smoothAt.of_le le_top)
      ((BlockPoint.smooth_mk b z).of_le le_top),
    BlockPoint.diff_mk]
  rfl

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [Boundaryless X] [CompactSpace X] in
/-- Evaluate the pullback density using compatibility of axes. -/
theorem den_pull {b : Bool} {z : Pants × Pants} (hz : z ∈ c.U b)
    (e : (Fin 4 → ℝ) →L[ℝ] (V × V)) :
    Gram.density (Riemannian.pullWithin (c.chart b) (c.U b) c.g z) e =
      |areaVolume (BlockPoint.area (BlockPoint.mk b z)) (Density.col e)| := by
  have hd : BlockPoint.mk b z ∈ c.domain := interior_subset hz
  obtain ⟨ω, hw, he⟩ := c.cut.area hd.1 hd.2
  rw [Riemannian.pullWithin, Gram.density_pull, c.diff_chart hz, ← he, areaVolume_pull]
  change Gram.density (c.g (c.q (BlockPoint.mk b z))) _ = _
  rw [(c.valid _).den_eq hw, Density.col_comp, areaVolume, div_eq_mul_one_div, mul_comm]
  rfl

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [Boundaryless X] [CompactSpace X] in
/-- Equality on appended frames implies equality of densities. -/
theorem den_eq (b : Bool) :
    EqOn (productMetric.density 4) ((Riemannian.pullWithin (c.chart b) (c.U b) c.g).density 4) (c.U b) := by
  intro z hz
  funext e
  have hm := Density.someFrame_bijective dim2
  obtain ⟨A, rfl⟩ := Density.factor _ (Density.append_bijective _ _ hm hm) e
  rw [Riemannian.density, Riemannian.density, Gram.density_comp, Gram.density_comp, den_append b, c.den_pull hz]

omit [Boundaryless X] [CompactSpace X] in
theorem chart_map (b : Bool) :
    (μ.prod μ).map (c.chart b) = c.g.volumeMeasure.restrict (c.chart b '' c.U b) := by
  rw [← c.measure_U b]
  have hu := uniqueDiffOnLeaves_of_isOpen (c.isOpen_U b)
  have hs : SmoothOn 1 (c.chart b) (c.U b) :=
    fun _ hz ↦ ((c.chart_localDiffeomorphismAt (interior_subset hz)).smoothAt.of_le le_top).smoothWithin
  have hi : InjOn (c.chart b) (c.U b) :=
    fun _ hz _ hz' he ↦ (c.chart_eq hz hz' he).2
  apply ChangeOfVariables.map_restrict_one
  exact Riemannian.cov_of_density_eq dim4 c.dim hu (c.isOpen_U b).measurableSet hs hi
    (fun _ hz e ↦ congrFun (c.den_eq b hz) e)

omit [Boundaryless X] [CompactSpace X] in
/-- Discarding faces is safe in the target as well. -/
theorem image_null (b : Bool) :
    c.g.volumeMeasure (c.chart b '' (BlockPoint.mk b ⁻¹' c.domain \ c.U b)) = 0 := by
  have hc : MeasurableSet (Pants.core ×ˢ Pants.core) :=
    (Pants.isClosed_core.prod Pants.isClosed_core).measurableSet
  have hn : productMetric.volumeMeasure (BlockPoint.mk b ⁻¹' c.domain \ c.U b) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    have ha := c.ae_U b
    rw [measure_product, ae_restrict_iff' hc] at ha
    filter_upwards [ha] with z hz
    exact fun h ↦ h.2 (hz h.1.1)
  have hs : SmoothOn 1 (c.chart b) (BlockPoint.mk b ⁻¹' c.domain \ c.U b) :=
    fun _ hz ↦ ((c.chart_localDiffeomorphismAt hz.1).smoothAt.of_le le_top).smoothWithin
  have hg : productMetric.SmoothMetric 0 :=
    Pants.metric_good.cross_zero Pants.metric_good
  exact Riemannian.volumeMeasure_image_null c.g (dim4.trans c.dim.symm) hs (subset_univ _) MeasurableSet.univ
    (fun x _ ↦ hg x) hn

omit [Boundaryless X] [CompactSpace X] in
theorem cover :
    ∀ᵐ x ∂c.g.volumeMeasure, x ∈ (c.chart false '' c.U false) ∪ (c.chart true '' c.U true) := by
  have hn : ∀ᵐ x ∂c.g.volumeMeasure, ∀ b, x ∉ c.chart b '' (BlockPoint.mk b ⁻¹' c.domain \ c.U b) :=
    ae_all_iff.mpr fun b ↦ measure_eq_zero_iff_ae_notMem.mp (c.image_null b)
  filter_upwards [hn, measure_eq_zero_iff_ae_notMem.mp c.cut.wall_null] with x hx hw
  obtain ⟨⟨b,z⟩, hz, he⟩ := blockMap_surjective (c.ι.symm x)
  have he : c.chart b z = x := c.ι.eq_symm_apply.mp he
  subst x
  have hu : z ∈ c.U b :=
    by_contradiction fun h ↦ hx b ⟨z, ⟨⟨hz, hw⟩, h⟩, rfl⟩
  cases b
  · exact Or.inl ⟨z, hu, rfl⟩
  · exact Or.inr ⟨z, hu, rfl⟩

omit [Boundaryless X] [CompactSpace X] in
public theorem volume :
    MeasureDecomposition (μ.prod μ) (fun b ↦ c.q ∘ inc b) c.g.volumeMeasure := by
  suffices MeasureDecomposition (μ.prod μ) c.chart c.g.volumeMeasure from this.comp (mp_order μ)
  refine MeasureDecomposition.of_partition ?_ ?_ c.cover ?_ c.chart_map
  · intro b
    apply IsOpen.measurableSet
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact (c.chart_localDiffeomorphismAt (interior_subset hz)).localHomeomorphismAt.image_mem ((c.isOpen_U b).mem_nhds hz)
  · apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    cases (c.chart_eq hz hz' he.symm).1
  · intro b
    rw [← c.measure_U b]
    refine ContinuousOn.aemeasurable ?_ (c.isOpen_U b).measurableSet
    exact fun z hz ↦ (c.chart_localDiffeomorphismAt (interior_subset hz)).smoothAt.continuousAt.continuousWithinAt

omit [Boundaryless X] [CompactSpace X] in
public theorem volume_total : c.g.volumeMeasure.real univ = 8 * Real.pi ^ 2 := by
  rw [measureReal_def, c.volume.univ_eq,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
    μ_univ, ENNReal.toReal_ofReal (by positivity)]
  ring

end TransferGeometry
end Yamabe.Surgery.Hardy

end

end OAI
