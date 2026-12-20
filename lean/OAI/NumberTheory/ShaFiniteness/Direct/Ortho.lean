module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks

/-!
# Direct blocks from projectors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Ortho

open OAI.NumberTheory.HeckeWeil.AR Stage Obj

variable {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
variable {p : ι → X ⟶ₒ X} (hp : Ortho p) (h1 : ∑ i, p i = 1)

/-- Projector blocks. -/
def blocks (hp : Ortho p) (h1 : ∑ i, p i = 1) : Blocks X.Cut ι where
  block i := (p i).range
  cover := iSup_map h1 fun _ => Hom.Stable.top
  mass := (hp.len_eq_sum h1 fun _ => Hom.Stable.top).symm

lemma blocks_block (i) : (hp.blocks h1).block i = (p i).range := rfl

lemma blocks_inf {i U} (h : (p i).Stable U) :
    (hp.blocks h1).block i ⊓ U = (p i).map U :=
  (inf_comm ..).trans (Hom.map_eq_inf (hp.sq i) h).symm

lemma apply_of_mem_block {x i} (hx : x ∈ (hp.blocks h1).block i)
    (j) [Decidable (j = i)] : p j x = if j = i then x else 0 := by
  obtain ⟨y, rfl⟩ := Hom.mem_range.mp hx
  rw [← Hom.mul_apply]
  split
  · subst j
    rw [hp.sq]
  · rw [hp.mul ‹_›, Hom.zero_apply]

lemma stable_of_le_block {U i} (h : U ≤ (hp.blocks h1).block i) (j) :
    (p j).Stable U := by
  classical
  refine Hom.map_le.mpr fun _ hx => ?_
  rw [hp.apply_of_mem_block h1 (h hx)]
  split
  · exact hx
  · exact U.zero_mem

lemma blocks_split (U) :
    (hp.blocks h1).Split U ↔ ∀ i, (p i).Stable U := by
  constructor
  · intro h i
    rw [← h]
    exact Hom.Stable.iSup fun _ => hp.stable_of_le_block h1 inf_le_left i
  · intro h
    rw [Blocks.Split, Blocks.glue]
    exact (iSup_congr fun i => hp.blocks_inf h1 (h i)).trans (iSup_map h1 h)

lemma blocks_mask (s : Finset ι) :
    (hp.blocks h1).mask s = (∑ i ∈ s, p i).range := by
  classical
  apply Eq.symm
  apply eq_of_len_eq
  · exact Hom.sum_map_le fun _ hi => (hp.blocks h1).block_le_mask hi
  · rw [← Hom.map_top, hp.len_sum_map (fun _ _ => Hom.Stable.top), Blocks.len_mask]
    simp [blocks_block]

end OAI.NumberTheory.ShaFiniteness.Ortho
