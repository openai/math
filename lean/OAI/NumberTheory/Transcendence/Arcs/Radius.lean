module

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Convex.PathConnected

/-! # Positive radius
The scale factor used for the radial coordinate in the expanding-arcs theorem. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

abbrev Radius := { x : ℝ // 0 < x }

instance Radius.topologicalGroup : IsTopologicalGroup Radius where
  continuous_mul := (continuous_fst.subtype_val.mul continuous_snd.subtype_val).subtype_mk _
  continuous_inv := (continuous_subtype_val.inv₀ fun x => x.2.ne').subtype_mk _

instance Radius.locallyCompactSpace : LocallyCompactSpace Radius :=
  (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace

instance Radius.pathConnectedSpace : PathConnectedSpace Radius :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).isPathConnected Set.nonempty_Ioi)

end OAI.NumberTheory.Transcendence.Arcs
