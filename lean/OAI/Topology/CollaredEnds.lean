import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import OAI.Topology.VanKampen.Transport

/-!
A collar parametrizes an open neighborhood of the boundary by a product with the half-open unit
interval.
-/

/-! ## Collars -/

namespace OAI.Topology.CollaredEnds

open _root_.Topology TopologicalSpace Function Set

variable {X Y Z W E F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace F]

abbrev CollarInterval := Ico (0 : ℝ) 1

abbrev origin : CollarInterval := ⟨0, le_rfl, zero_lt_one⟩

structure OpenPatch (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  map : C(X, Y)
  isOpenEmbedding_map : IsOpenEmbedding map

instance : FunLike (OpenPatch X Y) X Y where
  coe p := p.map
  coe_injective := fun _ _ h => by cases ‹OpenPatch X Y›; cases ‹OpenPatch X Y›; congr; exact DFunLike.coe_injective h

namespace OpenPatch
variable (p : OpenPatch X Y)

@[fun_prop] lemma isOpenEmbedding : IsOpenEmbedding p := p.isOpenEmbedding_map

@[continuity, fun_prop] lemma continuous : Continuous p := p.isOpenEmbedding.continuous

abbrev image : Set Y := range p

lemma isOpen_image : IsOpen p.image := p.isOpenEmbedding.isOpen_range

lemma mem_image (x) : p x ∈ p.image := mem_range_self _

end OpenPatch

/-- A full width topological collar. -/
abbrev Collar (M Y : Type) [TopologicalSpace M] [TopologicalSpace Y] :=
  OpenPatch (Y×CollarInterval) M

namespace Collar

variable (q : Collar X Y)

def boundaryMap (x : Y) := q (x, origin)

abbrev boundary := Set.range q.boundaryMap

@[continuity, fun_prop] lemma isEmbedding_boundaryMap : IsEmbedding q.boundaryMap :=
  q.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft origin)

lemma isClosed_boundary [CompactSpace Y] [T2Space X] : IsClosed q.boundary :=
  (isCompact_range q.isEmbedding_boundaryMap.continuous).isClosed

end Collar

end OAI.Topology.CollaredEnds

/-! ## The closed 2-disk -/

namespace OAI.Topology.CollaredEnds

open Set Function Filter _root_.Topology TopologicalSpace Metric
noncomputable section
abbrev Disk := closedBall (0 : ℂ) 1

abbrev diskCenter : Disk := ⟨0, by simp⟩

instance : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)

instance : PathConnectedSpace Disk :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_closedBall (0 : ℂ) 1).isPathConnected
   ⟨_, diskCenter.property⟩)

end

end OAI.Topology.CollaredEnds
