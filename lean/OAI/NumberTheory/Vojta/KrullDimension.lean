module

public import Mathlib.Topology.KrullDimension

/-! # Positive Krull dimension of irreducible spaces -/

open TopologicalSpace Topology

namespace OAI.NumberTheory.Vojta

attribute [local instance] specializationOrder in
public lemma nontrivial_iff_topologicalKrullDim_pos (X : Type*) [TopologicalSpace X] [QuasiSober X]
    [T0Space X] [IrreducibleSpace X] :
    Nontrivial X ↔ 0 < topologicalKrullDim X := by
  let : OrderTop (IrreducibleCloseds X) :=
    { top := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
      le_top := fun _ => Set.subset_univ _ }
  rw [topologicalKrullDim, Order.krullDim_pos_iff_of_orderTop]
  exact (irreducibleSetEquivPoints (α := X)).symm.toEquiv.nontrivial_congr

end OAI.NumberTheory.Vojta
