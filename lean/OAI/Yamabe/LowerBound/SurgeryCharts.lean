module

public import OAI.Yamabe.LowerBound.ScalarCost

/-!
Chart and overlap conditions for extending a collapsing cometric across a surgery region.
-/

namespace OAI

public section

open Filter Set Topology

namespace Yamabe.LowerBound

open MetricCollapse Manifolds
open scoped Yamabe.NormedInstances

venues X A
venues Y B
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SurgeryExtension (s : FamilyField X) (j : Y → X) (z : Set Y) (f : E → Y) (o : Set E) where
  closed : IsClosed z
  localDiffeomorphismAt_off_core : ∀ y ∉ z, LocalDiffeomorphismAt ⊤ j y
  injOn_compl : InjOn j zᶜ
  open_o : IsOpen o
  localDiffeomorphismAt_chart : ∀ x ∈ o, LocalDiffeomorphismAt ⊤ f x
  cover : z ⊆ f '' o
  -- MetricCollapse in the chart off z respects some fixed vertical subspace.
  V : Submodule ℝ E
  collapse_on_overlap : ∀ x ∈ o, f x ∉ z → LocalDecomposition V (s.pull (j ∘ f)) x True
  -- Cutoff for plugging: one near z, zero near edge of chart.
  χ : E → ℝ
  regular_cutoff : ∀ x ∈ o, SmoothAt ⊤ χ x ∧ ConstantAlong V χ x
  cutoff_mem_Icc : ∀ x ∈ o, χ x ∈ Icc 0 1
  cutoff_one_near_core : ∀ x ∈ o, f x ∈ z → ∀ᶠ w in 𝓝 x, χ w = 1
  cutoff_support_subset : closure (f '' (o ∩ Function.support χ)) ⊆ f '' o
  -- Data of a trivial active collapse: background metric and one direction.
  gram : Gram E
  isGram : IsGram gram
  d : E
  d_mem : d ∈ V
  d_ne : d ≠ 0
  -- χ descends; overlaps develop by affine isometries preserving d.
  deck : ∀ x ∈ o, ∀ y ∈ o, f x = f y →
    χ x = χ y ∧ ∃ L : E →L[ℝ] E,
      L d = d ∧ (∀ u v, gram (L u) (L v) = gram u v) ∧
        ∀ᶠ w in 𝓝 x, f w = f (y + L (w - x))

end Yamabe.LowerBound

end

end OAI
