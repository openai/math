module

public import OAI.Yamabe.LowerBound.Block.BoundaryDistance
public import OAI.Yamabe.LowerBound.StretchingConditions
public import OAI.Yamabe.Surgery.BlockAssembly

/-!
The cometric agrees with the pants product deep inside each block and collapses on the
complementary region.
-/

namespace OAI

public section
namespace Yamabe.LowerBound.Block

open Manifolds Surgery MetricCollapse
open scoped Yamabe.NormedInstances

/-- A shape on the closed block manifold with the required local tameness
and exactness: product of stretched pants on the deep parts, collapsing on
the remainder. -/
structure CollapsingModel (s : FamilyField blockManifold) (d : ℝ) (g : FamilyField Pants) : Prop where
  regular : RegularFamily s
  stretch : ∃ ρ, StretchedFamily ρ d g
  deep (x : BlockPoint) (hx : d < depth x) : s.pull blockMap x = g.cross g x.coordinates
  collapse_off_interior (y : blockManifold) (hy : y ∉ blockMap '' {x | d < depth x}) : DecomposableAt s y True

end Yamabe.LowerBound.Block

end

end OAI
