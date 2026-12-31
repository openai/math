module

public import OAI.NumberTheory.Langlands.Recording.Permutations

/-!
# Permutation packing by greedy weighted sum
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

namespace SP
open scoped BigOperators
universe u

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {S : Type} [Fintype S]

def diff (p q : Perm I) : ℕ := #{i | p i ≠ q i}

theorem diff_comm (p q : Perm I) : diff p q = diff q p := by
  simp [diff,ne_comm]

def Packed (p : S → Perm I) : Prop :=
  Pairwise fun s t => Fintype.card I ≤ 4 * diff (p s) (p t)

private def weight (p : Perm I) (q : I → I) : ℕ :=
  ∏ i, if p i = q i then Fintype.card I else 1

private theorem weight_sum (p : Perm I) :
    (∑ q : Perm I, weight p q) ≤ (2 * Fintype.card I) ^ Fintype.card I := by
  let e : Perm I ↪ (I → I) := ⟨_, DFunLike.coe_injective⟩
  calc
    _ = ∑ q ∈ univ.map e, weight p q := (sum_map ..).symm
    _ ≤ ∑ q, weight p q := sum_le_sum_of_subset (subset_univ _)
    _ = ∏ i, ∑ j, if p i = j then Fintype.card I else 1 :=
      (Fintype.prod_sum (fun i (j:I) => if p i = j then Fintype.card I else 1)).symm
    _ ≤ ∏ _ : I, 2 * Fintype.card I := by
      refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
      intro i _
      have le (j : I) :
          (if p i = j then Fintype.card I else 1) ≤
          (if p i = j then Fintype.card I else 0) + 1 := by split <;> omega
      apply (sum_le_sum fun j _ => le j).trans
      simp [sum_add_distrib,two_mul]
    _ = _ := by simp

variable {b : ℕ} (hb : 2 ≤ b) (hi : Fintype.card I = half b)
    (hs : Fintype.card S = 2 ^ (b * half b))

include hi in
private theorem weight_small {p q : Perm I} (h : weight p q < 2 ^ (6*b*half b)) :
    Fintype.card I ≤ 4 * diff p q := by
  let k := #{i | p i = q i}
  have e : k + diff p q = half b := by
    rw [← hi, ← card_univ]
    exact card_filter_add_card_filter_not _
  rw [weight,prod_ite,prod_const,prod_const,one_pow,mul_one,hi,half,← pow_mul] at h
  have lt : 8*b*k < 6*b*half b := lt_of_not_ge (fun hn => h.not_ge
    (pow_le_pow_right₀ (by decide) hn))
  rw [hi]
  by_contra! hd
  have : 3 * half b ≤ 4 * k := by omega
  linarith only [lt,Nat.mul_le_mul_left b this]

include hb in
private theorem room :
    2 ^ (b * half b) * (2 * half b) ^ half b <
      Nat.factorial (half b) * 2 ^ (6*b*half b) := by
  let k := 2 ^ (8*b-1)
  have e : half b = k+k := by
    unfold k half; rw [← mul_two, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have le : k ^ k ≤ Nat.factorial (half b) := by
    rw [e]
    exact (pow_le_pow_left' (Nat.le_succ k) k).trans
      ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
        Nat.factorial_mul_pow_le_factorial)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ le)
  conv_lhs => arg 2; arg 1; rw [half, ← pow_succ']
  change _ < (2 ^ (8*b-1))^k * _
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,e]
  apply pow_lt_pow_right₀ (by decide)
  have pos : 0 < k := by unfold k; positivity
  nlinarith [congrArg (· * k) (Nat.sub_add_cancel (by omega : 1 ≤ 8*b))]

include hb hi hs

private theorem fresh (p : S → Perm I) :
    ∃ q, ∀ s, Fintype.card I ≤ 4 * diff (p s) q := by
  have h : ∑ q : Perm I, ∑ s, weight (p s) q < ∑ _ : Perm I, 2 ^ (6*b*half b) := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum fun s _ => weight_sum (p s))
    simp only [sum_const,card_univ,smul_eq_mul,Fintype.card_perm,hi,hs]
    exact room hb
  obtain ⟨q,_,hq⟩ := exists_lt_of_sum_lt h
  exact ⟨q,fun s => weight_small hi
    (lt_of_le_of_lt (single_le_sum (f:=fun t => weight (p t) q) (fun _ _ => Nat.zero_le _) (mem_univ s)) hq)⟩

theorem pack : ∃ p : S → Perm I, Packed p := by
  classical
  suffices aux : ∀ A : Finset S, ∃ p : S → Perm I, ∀ s ∈ A, ∀ t ∈ A,
      s ≠ t → Fintype.card I ≤ 4 * diff (p s) (p t) by
    obtain ⟨p,h⟩ := aux univ
    exact ⟨p,fun {s t} => h s (mem_univ _) t (mem_univ _)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert r A _ ih =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,hq⟩ := fresh hb hi hs p
    refine ⟨fun t => if t=r then q else p t, fun s hs t ht ne => ?_⟩
    dsimp only
    split <;> split
    · exact absurd (by subst_vars; rfl) ne
    · rw [diff_comm]; apply hq
    · apply hq
    · rename_i h1 h2
      exact h s ((mem_insert.mp hs).resolve_left h1) t ((mem_insert.mp ht).resolve_left h2) ne

end OAI.NumberTheory.Langlands.Recording.SP
