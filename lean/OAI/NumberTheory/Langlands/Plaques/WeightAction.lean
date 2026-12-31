module

public import OAI.NumberTheory.Langlands.Plaques.PlaqueWeight

/-!
# Action on weights and testing on plaques
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open Set MulOpposite

variable {J D : Type*} [Group J] [MulAction Jᵐᵒᵖ D] [TopologicalSpace J]
variable (P : Plaques J D)

def chip {s : Set D} (h : s ∈ P.small) : P.weights :=
  ⟨ind s, P.simple_le_weights (P.ind_mem_simple h)⟩

lemma chip_val {s : Set D} (h : s ∈ P.small) : (P.chip h).val = ind s := rfl

lemma weight_test (q : P.weights → Prop) (hc : IsClosed {x | q x})
    (h0 : q 0) (hi : ∀ s (h : s ∈ P.small), q (P.chip h))
    (ha : ∀ x y, q x → q y → q (x+y)) (hm : ∀ (c : ℂ) x, q x → q (c • x))
    (x : P.weights) : q x := by
  obtain ⟨s,hs,e⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hc
  have H (z : BFun D) (hz : z ∈ P.simple) : q ⟨z, P.simple_le_weights hz⟩ := by
    induction hz using Submodule.span_induction with
    | mem _ h => obtain ⟨_,ht,rfl⟩ := h; exact hi _ ht
    | zero => exact h0
    | add _ _ _ _ hx hy => exact ha _ _ hx hy
    | smul _ _ _ hx => exact hm _ _ hx
  have sub : (P.simple : Set (BFun D)) ⊆ s := fun z hz =>
    (Set.ext_iff.mp e ⟨_,_⟩).mpr (H z hz)
  exact (Set.ext_iff.mp e x).mp (closure_minimal sub hs x.property.1)

lemma chip_union {s t : Set D} (hs : s ∈ P.small) (ht : t ∈ P.small)
    (h : Disjoint s t) :
    P.chip (P.ring.union_mem hs ht) = P.chip hs + P.chip ht := by
  ext d
  exact congrFun (Set.indicator_union_of_disjoint h (fun _ => (1:ℂ))) d

@[simp] lemma chip_empty : P.chip P.ring.empty_mem = 0 := by
  ext d
  simp [chip_val, ind_apply]

variable [IsTopologicalGroup J]

def chipAct (j : J) : P.weights →L[ℂ] P.weights :=
  ContinuousLinearMap.restrict (act j) (fun _ => P.act_weights j)

def rep : J →* Module.End ℂ P.weights where
  toFun j := (P.chipAct j).toLinearMap
  map_one' := LinearMap.ext fun x => Subtype.ext (act_one x.val)
  map_mul' i j := LinearMap.ext fun x => Subtype.ext (act_mul i j x.val)

lemma rep_val (j : J) (x : P.weights) : (P.rep j x).val = act j x.val := rfl

lemma rep_chip (j : J) {s : Set D} (hs : s ∈ P.small) :
    P.rep j (P.chip hs) = P.chip (P.trans_small hs j) :=
  Subtype.ext (act_ind j s)

end OAI.NumberTheory.Langlands.Plaques
