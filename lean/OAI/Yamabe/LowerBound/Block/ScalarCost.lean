module

public import OAI.Yamabe.LowerBound.Block.ProductRegion
public import OAI.Yamabe.LowerBound.ScalarCost
import OAI.Yamabe.LowerBound.Transfer
import OAI.Yamabe.MetricCollapse.SmoothMetrics
import OAI.Yamabe.MetricCollapse.Pullback
import OAI.Yamabe.MetricCollapse.CometricAlgebra
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.Pants.Surface
import OAI.Yamabe.Manifolds.Density.Product
import OAI.Yamabe.Manifolds.Riemannian.ProductMetric
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.AtlasLocalCharts

/-!
The two products of pants contribute at most 128π². The contribution from outside the block
interiors tends to zero.
-/

namespace OAI

noncomputable section

open Filter Set MeasureTheory

namespace Yamabe.LowerBound.Block

open Manifolds Surgery MetricCollapse
open scoped Yamabe.NormedInstances

variable {s : FamilyField blockManifold} {d ρ : ℝ} {g : FamilyField Pants}

/-- The product has scalar curvature −4 and volume at most 4π². -/
private theorem product_scalarCost (hg : StretchedFamily ρ d g) (n : ℕ) (v : Set (Pants × Pants)) :
    scalarCost ((g.cross g).metric n) v ≤ 64 * Real.pi ^ 2 := by
  let m := g.metric n
  let p := m.cross m
  have inv (x) : (g x n 1).IsInvertible :=
    .of_isInvertible_inverse (hg.regular_metric n x).isGram.isInvertible
  rw [show (g.cross g).metric n = p from
    funext fun x => CometricFamily.metric_cross (inv x.1) (inv x.2)]

  have sq : (fun x => p.scalar x ^ 2) = fun _ => (16 : ℝ) := by
    funext x
    dsimp only [p, m]
    rw [← Prod.eta x,
      Riemannian.scalar_cross ((hg.regular_metric n x.1).of_le le_top) ((hg.regular_metric n x.2).of_le le_top),
      hg.scalar_eq, hg.scalar_eq]
    norm_num
  have vol : p.volumeMeasure.real v ≤ (2 * Real.pi) * (2 * Real.pi) := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    apply le_trans (measure_mono (subset_univ v))
    rw [Riemannian.volumeMeasure_cross (hg.regular_metric n) (hg.regular_metric n), ← univ_prod_univ,
      ENNReal.ofReal_mul (by positivity)]
    have : IsFiniteMeasure (g.metric n).volumeMeasure := ⟨(hg.volume_le n).trans_lt ENNReal.ofReal_lt_top⟩
    exact (Measure.prod_prod_le _ _).trans (mul_le_mul' (hg.volume_le n) (hg.volume_le n))
  rw [scalarCost, sq, setIntegral_const, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right vol (show (0 : ℝ) ≤ 16 by norm_num)).trans_eq (by ring)

-- Transfer from the model on each of the two blocks.
private def chart (b : Bool) :=
  blockMap ∘ BlockPoint.mk b

private def blockInterior (d : ℝ) (b : Bool) : Set (Pants × Pants) :=
  {x | d < depth (.mk b x)}

private def interiorImage (d : ℝ) (b : Bool) : Set blockManifold :=
  chart b '' blockInterior d b

private theorem blockInterior_open (d : ℝ) (b : Bool) : IsOpen (blockInterior d b) :=
  isOpen_lt continuous_const (continuous_depth.comp (BlockPoint.continuous_mk b))

variable {b : Bool} {x : Pants × Pants}

private theorem mem_interior_core (hd : 0 < d) (hx : x ∈ blockInterior d b) :
    BlockPoint.mk b x ∈ interior BlockPoint.core :=
  depth_pos.mp (hd.trans hx)

private theorem blockInterior_localDiffeomorphismAt (hd : 0 < d) (x)
    (hx : x ∈ blockInterior d b) : LocalDiffeomorphismAt ⊤ (chart b) x :=
  (localDiffeomorphismAt_blockMap (interior_subset (mem_interior_core hd hx))).comp (BlockPoint.localDiffeomorphismAt_mk b x)

private theorem interiorImage_open (hd : 0 < d) (b : Bool) : IsOpen (interiorImage d b) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← (blockInterior_localDiffeomorphismAt hd x hx).map_nhds_eq]
  exact image_mem_map ((blockInterior_open d b).mem_nhds hx)

private theorem interiorImage_cost (hs : CollapsingModel s d g) (n : ℕ) (b : Bool) :
    scalarCost (s.metric n) (interiorImage d b) ≤ 64 * Real.pi ^ 2 := by
  obtain ⟨_, hg⟩ := hs.stretch
  have hd := hg.δ_pos
  have inj : InjOn (chart b) (blockInterior d b) :=
    fun _ hx _ hy he => congrArg BlockPoint.coordinates (blockMap_injOn (mem_interior_core hd hx) (mem_interior_core hd hy) he)
  refine le_trans (le_of_eq ?_) (product_scalarCost hg n (blockInterior d b))
  refine scalarCost_image (hs.regular.regular_metric n) (blockInterior_open d b) (blockInterior_localDiffeomorphismAt hd) inj ?_
  intro x hx
  rw [← s.metric_pull (blockInterior_localDiffeomorphismAt hd x hx)]
  refine congrArg (fun q => CometricFamily.metric q n) ?_
  rw [chart, s.pull_comp (localDiffeomorphismAt_blockMap (interior_subset (mem_interior_core hd hx))) (BlockPoint.localDiffeomorphismAt_mk b x),
    FamilyField.pull_apply, BlockPoint.diff_mk, hs.deep (.mk b x) hx]
  exact (CometricFamily.pull_id _).symm

/-- Summing the two main costs and collapsing the rest. -/
public theorem CollapsingModel.hasCostBound (hs : CollapsingModel s d g) : HasCostBound s := by
  obtain ⟨_, hg⟩ := hs.stretch
  have hd := hg.δ_pos
  refine HasCostBound.of_open hs.regular ((interiorImage_open hd false).union (interiorImage_open hd true)) ?_ ?_
  · refine fun y hy => hs.collapse_off_interior y fun h => hy ?_
    obtain ⟨⟨b, x⟩, hx, rfl⟩ := h
    have h : blockMap (.mk b x) ∈ interiorImage d b := ⟨x, hx, rfl⟩
    cases b
    · exact .inl h
    · exact .inr h
  · have dis : Disjoint (interiorImage d false) (interiorImage d true) := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
      have he := blockMap_injOn (mem_interior_core hd hz) (mem_interior_core hd hx) he
      cases he
    intro ε hε
    refine Eventually.of_forall fun n => ?_
    rw [scalarCost_union (hs.regular.regular_metric n) dis (interiorImage_open hd true).measurableSet]
    refine (add_le_add (interiorImage_cost hs n false) (interiorImage_cost hs n true)).trans ?_
    exact (le_of_eq (by ring)).trans (le_add_of_nonneg_right hε.le)

end Yamabe.LowerBound.Block

end

end OAI
