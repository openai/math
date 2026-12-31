module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic

/-!
# Dyadic blocks of coordinates
-/

@[expose] public section

noncomputable section

open Finset

namespace OAI.NumberTheory.Langlands.Law

/-- Structure indexing doubling arguments. Only asks for *some*
permutations. -/
structure Blocks (ι : Type*) [Fintype ι] (n : ℕ) where
  start : ι
  part : ℕ → Finset ι
  step : ℕ → Equiv.Perm ι
  begin_eq : part 0 = {start}
  end_eq : part n = univ
  disjoint (j) (hj : j < n) : Disjoint (part j) ((part j).map (step j).toEmbedding)
  double (j) (hj : j < n) :
    part (j+1) = (part j).disjUnion _ (disjoint j hj)

namespace Blocks

variable {ι : Type*} [Fintype ι] {n : ℕ} (B : Blocks ι n)

theorem card_part (j : ℕ) (hj : j ≤ n) : (B.part j).card = 2 ^ j := by
  induction j with
  | zero => simp [B.begin_eq]
  | succ j ih =>
    rw [B.double _ hj, card_disjUnion, card_map, ih (Nat.le_of_succ_le hj), Nat.pow_succ]
    omega

include B in
theorem card : Fintype.card ι = 2 ^ n := by
  simpa [B.end_eq] using B.card_part n le_rfl

private def flipNat (m x : ℕ) : ℕ :=
  if x < m then x+m else if x < m+m then x-m else x

private theorem flipNat_flip (m x : ℕ) : flipNat m (flipNat m x) = x := by
  unfold flipNat
  split_ifs <;> omega

private def flipFin {k : ℕ} (m : ℕ) (hm : m+m ≤ k) : Equiv.Perm (Fin k) :=
  let f : Fin k → Fin k := fun x =>
    ⟨flipNat m x, by unfold flipNat; split_ifs <;> omega⟩
  let h : Function.Involutive f := fun x => Fin.ext (flipNat_flip m x)
  ⟨f, f, h, h⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem exists_equiv (e : ι ≃ Fin (2 ^ n)) :
    ∃ B : Blocks ι n, B.start = e.symm ⟨0, Nat.two_pow_pos _⟩ := by
  classical
  have bd (j) (h : j < n) : 2^j + 2^j ≤ 2^n := by
    rw [← Nat.mul_two, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  let start := e.symm ⟨0, Nat.two_pow_pos _⟩
  let part (j) := univ.filter fun i => (e i).val < 2 ^ j
  let step (j) := if h : j < n then
    e.trans ((flipFin (2^j) (bd j h)).trans e.symm)
    else Equiv.refl ι
  have hs (j) (h : j < n) (i : ι) :
      i ∈ (part j).map (step j).toEmbedding ↔
        2 ^ j ≤ (e i).val ∧ (e i).val < 2 ^ (j+1) := by
    simp only [mem_map, Equiv.coe_toEmbedding, ← (step j).eq_symm_apply,
      exists_eq_right]
    simp only [part, step, mem_filter, mem_univ, true_and, dite_eq_left h, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Nat.pow_succ]
    change flipNat _ _ < _ ↔ _
    unfold flipNat
    split_ifs <;> omega
  have disjoint (j) (h : j < n) :
      Disjoint (part j) ((part j).map (step j).toEmbedding) := by
    rw [disjoint_left]
    intro i hi h'i
    exact ((hs j h i).mp h'i).1.not_gt (mem_filter.mp hi).2
  refine ⟨⟨start, part, step, ?_, ?_, disjoint, ?_⟩, rfl⟩
  · ext i
    simp only [part, start, mem_filter, mem_univ, true_and, Nat.pow_zero, mem_singleton,
      e.eq_symm_apply, Fin.ext_iff]
    omega
  · ext i; simp [part]
  · intro j hj
    ext i
    rw [mem_disjUnion, hs j hj]
    simp only [part, mem_filter, mem_univ, true_and, Nat.pow_succ]
    omega

end Blocks
end OAI.NumberTheory.Langlands.Law

