module

public import OAI.NumberTheory.Langlands.SplitBuild
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Direct sums of layouts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


section Split

omit [Abel C]
variable [Finite ι] {F : ι → C}

/-- Direct sum of decompositions with a common label type. -/
def Split.pi (S : ∀ i, Split (F i) κ) : Split (bipro F) κ where
  proj s := bipro.map fun i => (S i).proj s
  proj_univ := by simp
  proj_empty := by simp
  proj_seq _ _ := by simp [bipro.map_seq_map, Split.proj_seq]
  proj_add_compl _ := by simp [← bipro.map_add]

@[simp] theorem Split.proj_pi (S : ∀ i, Split (F i) κ) (s : Set κ) :
    (pi S).proj s = bipro.map fun i => (S i).proj s := rfl

theorem Split.map_pi (S : ∀ i, Split (F i) κ) {μ : Type*} (f : κ → μ) :
    (pi S).map f = pi (fun i => (S i).map f) := rfl


namespace bipro

/-- Internal decomposition of the direct sum into individual summands. -/
def split (F : ι → C) : Split (bipro F) ι :=
  .pi fun i => .single _ i

open scoped Classical

theorem proj_split (F : ι → C) (s : Set ι) :
    (split F).proj s = map fun i => if i ∈ s then aid (F i) else 0 := rfl

theorem split_proj (F : ι → C) (s : Set ι) (i) :
    (split F).proj s ≫ₐ proj F i = if i ∈ s then proj F i else 0 := by
  by_cases hi : i ∈ s <;> simp [proj_split, hi]

theorem split_incl (F : ι → C) (s : Set ι) (i) :
    incl F i ≫ₐ (split F).proj s = if i ∈ s then incl F i else 0 := by
  by_cases hi : i ∈ s <;> simp [proj_split, hi]

@[simp] theorem split_proj_singleton (F : ι → C) (i) :
    (split F).proj {i} = proj F i ≫ₐ incl F i := by
  refine ext_in (fun j => ?_)
  by_cases h : j = i
  · subst j; simp [split_proj]
  · simp [split_proj, h, incl_proj_ne F (Ne.symm h)]

end bipro
end Split

variable [Finite ι] {F G : ι → C}


namespace bipro

@[simp] theorem split_block (F : ι → C) (i) :
    (split F).block i = (incl F i).range := by
  rw [Split.block, Split.part, split_proj_singleton]
  apply le_antisymm
  · exact Mor.range_seq_le _ _
  · conv_lhs => rw [← Mor.aid_seq (incl F i), ← incl_proj F i, Mor.seq_assoc]
    exact Mor.range_seq_le _ _

theorem blockwise_map (f : ∀ i, Mor (F i) (G i)) :
    (map f).Blockwise (split F) (split G) := by
  refine Mor.blockwise_iff_block.mpr fun i => ?_
  rw [split_block, split_block, Mor.sends_iff_push, ← Mor.range_seq, incl_map]
  exact Mor.range_seq_le _ _

omit [Abel C] in
theorem blockwise_incl_pi (S : ∀ i, Split (F i) κ) (i) :
    (incl F i).Blockwise (S i) (Split.pi S) :=
  fun s => (incl_map (fun j => (S j).proj s) i).symm

omit [Abel C] in
theorem blockwise_proj_pi (S : ∀ i, Split (F i) κ) (i) :
    (proj F i).Blockwise (Split.pi S) (S i) :=
  fun _ => map_proj ..

end bipro

namespace RelA

private theorem isSb_pi (r : ι → El X → Prop) (hr : ∀ i, IsSb (r i)) :
    IsSb (fun x => ∀ i, r i x) := by
  classical
  let := Fintype.ofFinite ι
  suffices h : ∀ u : Finset ι, IsSb (fun x => ∀ i ∈ u, r i x) by simpa using h Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty =>
    exact (⊤ : Sb X).isSb.congr fun x => by change True ↔ _; simp
  | @insert i u _ ih =>
    exact (Sb.isSb_inf ⟨_, hr i⟩ ⟨_, ih⟩).congr fun x => by
      change (r i x ∧ ∀ j ∈ u, r j x) ↔ _
      simp

/-- Direct sum of relations. -/
def pi (R : ∀ i, RelA (F i) (G i)) : RelA (bipro F) (bipro G) where
  rel x y := ∀ i, R i (bipro.proj F i x) (bipro.proj G i y)
  valid := by
    refine isSb_pi
      (fun i p => R i (bipro.proj F i (bip.fst.act p)) (bipro.proj G i (bip.snd.act p))) ?_
    intro i
    simp only [← Mor.seq_apply]
    exact ((R i).restrict (bip.fst ≫ₐ bipro.proj F i) (bip.snd ≫ₐ bipro.proj G i)).isSb

@[simp] theorem pi_rel (R : ∀ i, RelA (F i) (G i)) (x y) :
    pi R x y ↔ ∀ i, R i (bipro.proj F i x) (bipro.proj G i y) := .rfl

end RelA

namespace Layout

/-- Direct sum of layouts with a common label type. -/
def pi (L : ∀ i, Layout (F i) κ) : Layout (bipro F) κ where
  obj := bipro fun i => (L i).obj
  split := .pi fun i => (L i).split
  pack := .pi fun i => (L i).pack

theorem map_pi (L : ∀ i, Layout (F i) κ) {μ : Type*} (f : κ → μ) :
    (pi L).map f = pi (fun i => (L i).map f) := rfl

end Layout
end OAI.NumberTheory.Langlands
