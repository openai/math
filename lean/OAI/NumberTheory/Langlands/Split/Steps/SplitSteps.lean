module

public import OAI.NumberTheory.Langlands.LayoutSplit
public import OAI.NumberTheory.Langlands.BiproDefs
public import Mathlib.Algebra.BigOperators.Fin

/-! Making a Split from a chain of nested idempotents. -/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.Split

open scoped Ac

variable {C : Ac} {X Y : C} {n : ℕ}

/-- Successive prefix projectors from 0 to id. -/
structure Steps (X : C) (n : ℕ) where
  cut : ℕ → Mor X X
  first : cut 0 = 0
  last : cut n = aid X
  seq i j : cut i ≫ₐ cut j = cut (min i j)

namespace Steps

variable (s : Steps X n)

def atom (i : Fin n) : Mor X X := s.cut (i.val+1) - s.cut i.val

theorem atom_cut (i) (j) :
    s.atom i ≫ₐ s.cut j = if i.val < j then s.atom i else 0 := by
  rw [atom, Mor.sub_seq, seq, seq]
  split
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
  · rw [min_eq_right (by omega), min_eq_right (by omega), sub_self]

theorem atom_atom (i j) :
    s.atom i ≫ₐ s.atom j = if i = j then s.atom i else 0 := by
  rw [show s.atom j = s.cut _ - s.cut _ from rfl, Mor.seq_sub, atom_cut, atom_cut]
  split_ifs <;> first | omega | simp

theorem total : ∑ i, s.atom i = aid X := by
  unfold atom
  rw [Fin.sum_univ_eq_sum_range (fun i => s.cut (i+1)-s.cut i), Finset.sum_range_sub, s.last, s.first, sub_zero]

theorem atom_ext {f g : Mor X Y} (h : ∀ i, s.atom i ≫ₐ f = s.atom i ≫ₐ g) : f = g := by
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← s.total, Mor.sum_seq, Mor.sum_seq]
  exact Finset.sum_congr rfl fun _ _ => h _

def proj (a : Set (Fin n)) : Mor X X := ∑ i, if i ∈ a then s.atom i else 0

theorem atom_proj (i) (a) : s.atom i ≫ₐ s.proj a = if i ∈ a then s.atom i else 0 := by
  rw [proj, Mor.seq_sum, Finset.sum_eq_single i]
  · split <;> simp [atom_atom]
  · intro j _ h
    split <;> simp [atom_atom, Ne.symm h]
  · simp

/-- Split into the successive layers of a system of prefix projectors. -/
def split : Split X (Fin n) where
  proj := s.proj
  proj_univ := s.atom_ext fun _ => by simp [atom_proj]
  proj_empty := s.atom_ext fun _ => by simp [atom_proj]
  proj_seq a b := s.atom_ext fun i => by
    rw [← Mor.seq_assoc, atom_proj]
    by_cases h : i ∈ a <;> simp [h, atom_proj]
  proj_add_compl a := s.atom_ext fun i => by
    by_cases h : i ∈ a <;> simp [Mor.seq_add, atom_proj, h]

theorem split_proj_Iic (j : Fin n) : s.split.proj (Set.Iic j) = s.cut (j.val+1) :=
  s.atom_ext fun i => by
    rw [atom_cut, show s.split.proj = s.proj from rfl, atom_proj]
    simp [Nat.lt_succ_iff]

theorem natural (t : Steps Y n) (f : Mor X Y)
    (h : ∀ i, f ≫ₐ t.cut i = s.cut i ≫ₐ f) (a) :
    f ≫ₐ t.split.proj a = s.split.proj a ≫ₐ f := by
  change f ≫ₐ t.proj a = s.proj a ≫ₐ f
  rw [proj, proj, Mor.seq_sum, Mor.sum_seq]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [atom, Mor.seq_sub, h, h, ← Mor.sub_seq]
    rfl
  · simp

end Steps
end OAI.NumberTheory.Langlands.Split
