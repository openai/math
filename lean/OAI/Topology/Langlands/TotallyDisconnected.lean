module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Totally disconnected instances for matrices and units
-/

public section

namespace OAI.Topology.Langlands

variable {m n R : Type*} [TopologicalSpace R] [TotallyDisconnectedSpace R]

instance instTotallyDisconnectedSpaceMatrix :
    TotallyDisconnectedSpace (Matrix m n R) :=
  inferInstanceAs (TotallyDisconnectedSpace (m → n → R))

instance instTotallyDisconnectedSpaceUnits [Monoid R] :
    TotallyDisconnectedSpace Rˣ := by
  constructor
  intro t _ ht x hx y hy
  exact Units.val_injective
    ((ht.image _ Units.continuous_val.continuousOn).subsingleton
      ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)

end OAI.Topology.Langlands
