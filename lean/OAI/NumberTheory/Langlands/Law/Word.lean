module

public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Fintype.Basic

/-! # Word operations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Word

open Finset

variable {ι α : Type*}

/-- Swap positions in `s` between two words. -/
def flip (α : Type*) (s : Finset ι) :
    Equiv.Perm ((ι → α) × (ι → α)) := by
  classical
  let f (x : (ι → α) × (ι → α)) :=
    ((fun i => if i ∈ s then x.2 i else x.1 i), (fun i => if i ∈ s then x.1 i else x.2 i))
  have h : Function.Involutive f := by intro; ext <;> dsimp [f] <;> split <;> rfl
  exact ⟨f, f, h, h⟩

theorem flip_symm (s : Finset ι) : (flip α s).symm = flip α s := rfl

section
variable [DecidableEq ι]

theorem flip_fst (s : Finset ι) (x) (i) :
    (flip α s x).1 i = if i ∈ s then x.2 i else x.1 i := by
  unfold flip; split <;> simp_all

theorem flip_snd (s : Finset ι) (x) (i) :
    (flip α s x).2 i = if i ∈ s then x.1 i else x.2 i := by
  unfold flip; split <;> simp_all

end

theorem flip_disjUnion (s t : Finset ι) (h : Disjoint s t) :
    flip α (s.disjUnion t h) = (flip α s).trans (flip α t) := by
  classical
  ext x i <;> by_cases hi : i ∈ s
  all_goals
    try have ht := disjoint_left.mp h hi
    simp [flip_fst, flip_snd, *]

theorem flip_univ [Fintype ι] :
    flip α (univ : Finset ι) = Equiv.prodComm _ _ := by
  classical
  ext <;> simp [flip_fst, flip_snd]

/-- Act on words by permuting coordinates. -/
def perm (α : Type*) (p : Equiv.Perm ι) : Equiv.Perm (ι → α) :=
  Equiv.arrowCongr p (Equiv.refl α)

theorem perm_apply (p : Equiv.Perm ι) (x) (i) :
    perm α p x i = x (p.symm i) := rfl

theorem flip_map (s : Finset ι) (p : Equiv.Perm ι) :
    let u := Equiv.prodCongr (perm α p) (perm α p)
    u.trans (flip α (s.map p.toEmbedding)) = (flip α s).trans u := by
  classical
  dsimp
  ext <;> simp [perm_apply, flip_fst, flip_snd]

end OAI.NumberTheory.Langlands.Law.Word

