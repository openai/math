module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination

/-!
# A coboundary estimate

Given slot prices Fᵢ (indicators) choose a permutation which almost
equalizes their sum, in the supermodular order. Core ingredients:
a one-dimensional Steinitz lemma and a supermodular layering inequality.
-/

public section

namespace OAI.NumberTheory.Langlands.Law

open Finset

variable {ι : Type*}

-- One unit in arbitrary denominations can be carried across a word.

private theorem step [DecidableEq ι] {S : Finset ι} (h : S.Nonempty)
    (a : ι → ℕ) {n q c : ℕ}
    (ha : ∀ i ∈ S, a i ≤ n) (hc : c ≤ n)
    (ht : (∑ i ∈ S, a i) + c ≤ S.card * q) :
    ∃ i ∈ S, a i + c - q ≤ n ∧
      (∑ j ∈ S.erase i, a j) + (a i + c - q) ≤ (S.erase i).card * q := by
  obtain ⟨i,hi,p,r⟩ : ∃ i ∈ S, a i + c ≤ n + q ∧ (a i + c < q → ∀ j ∈ S, a j ≤ q) := by
    rcases le_total c q with hcq|hqc
    · by_cases h' : ∀ j ∈ S, a j ≤ q
      · obtain ⟨i,hi⟩ := h
        exact ⟨i,hi,add_le_add (ha i hi) hcq, fun _ => h'⟩
      · push Not at h'
        obtain ⟨i,hi,g⟩ := h'
        exact ⟨i,hi,add_le_add (ha i hi) hcq, by omega⟩
    · obtain ⟨i,hi,g⟩ : ∃ i ∈ S, a i ≤ q := by
        by_contra! hlt
        have hlt := sum_lt_sum_of_nonempty h hlt
        rw [sum_const, smul_eq_mul] at hlt
        omega
      exact ⟨i,hi,by omega,by omega⟩
  refine ⟨i,hi,by omega,?_⟩
  rcases lt_or_ge (a i + c) q with hl|hl
  · rw [Nat.sub_eq_zero_of_le hl.le, add_zero]
    simpa [smul_eq_mul] using (sum_le_sum (s := S.erase i)
      (fun j hj => r hl j (mem_of_mem_erase hj)))
  · have g := add_sum_erase S a hi
    have k : S.card * q = (S.erase i).card * q + q :=
      (by rw [← Nat.succ_mul, Nat.succ_eq_add_one, card_erase_add_one hi])
    omega

private theorem fill [DecidableEq ι] {S : Finset ι} (h : S.Nonempty)
    (a : ι → ℕ) {n q c : ℕ}
    (ha : ∀ i, a i ≤ n) (hc : c ≤ n)
    (ht : (∑ i ∈ S, a i) + c ≤ S.card * q) :
    ∃ (w : ι → ℕ) (σ : Equiv.Perm ι), (∀ i, w i ≤ n) ∧
      (∀ i, i ∉ S → σ i = i) ∧
      ∃ j ∈ S, w (σ j) = 0 ∧
        ∀ i ∈ S, a i + w (σ i) + (if i = j then c else 0) ≤ w i + q := by
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    obtain ⟨i,hi,p,t⟩ := step h a (fun i _ => ha i) hc ht
    rcases (S.erase i).eq_empty_or_nonempty with e|ne
    · rw [← insert_erase hi, e] at ht ⊢
      simp only [insert_empty_eq, sum_singleton, card_singleton, one_mul] at ht ⊢
      exact ⟨fun _ => 0, .refl _, fun _ => Nat.zero_le _, fun _ _ => rfl,
        i, mem_singleton_self i, rfl, by simpa⟩
    obtain ⟨w,σ,hw,hs,j,hj,hz,u⟩ := ih _ (erase_ssubset hi) ne p t
    have sj : j ≠ i := (mem_erase.mp hj).1
    have si : σ i = i := hs i (notMem_erase _ _)
    have av k (h : k ≠ i) : σ k ≠ i := fun e => h (σ.injective (e.trans si.symm))

    refine ⟨fun k => if k = i then a i + c - q else w k, (Equiv.swap i j).trans σ,
      fun k => by dsimp; split; exact p; exact hw k,
      ?_, i, hi, by simp [av j sj, hz], ?_⟩
    · intro k hk
      have u : k ≠ i := by rintro rfl; contradiction
      have v : k ≠ j := by rintro rfl; exact hk (mem_of_mem_erase hj)
      simpa [Equiv.swap_apply_of_ne_of_ne u v] using hs k (fun h => hk (mem_of_mem_erase h))
    · intro k hk
      rcases eq_or_ne k i with rfl|kn
      · simp [av j sj,hz]; omega
      rcases eq_or_ne k j with rfl|kj
      · simpa [si,sj,hz] using u k hj
      simpa [Equiv.swap_apply_of_ne_of_ne kn kj, av k kn, kn, kj] using
        u k (mem_erase.mpr ⟨kn,hk⟩)

/-- Ordered carry lemma, a one-dimensional Steinitz variant. -/
theorem cobound [Fintype ι] (a : ι → ℕ) {n q : ℕ} (ha : ∀ i, a i ≤ n)
    (h : (∑ i, a i) ≤ Fintype.card ι * q) :
    ∃ (w : ι → ℕ) (σ : Equiv.Perm ι), (∀ i, w i ≤ n) ∧
      ∀ i, a i + w (σ i) ≤ w i + q := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨fun _ => 0, .refl _, isEmptyElim,isEmptyElim⟩
  · obtain ⟨w,σ,hw,_,j,_,_,u⟩ := fill univ_nonempty a ha (Nat.zero_le n) (q := q) (by simpa)
    exact ⟨w,σ,hw,by simpa using u⟩

variable [Fintype ι] [DecidableEq ι]

private def upper (w : ι → ℕ) (k : ℕ) : Finset ι := {i | k < w i}

private def count (n : ℕ) (F : ℕ → Finset ι) (i : ι) := #{k ∈ range n | i ∈ F k}

private theorem count_upper {w : ι → ℕ} {n : ℕ} (i : ι) (hw : w i ≤ n) :
    count n (upper w) i = w i := by
  have h : {k ∈ range n | i ∈ upper w k} = range (w i) := by
    ext; simp [upper]; omega
  rw [count,h, card_range]

variable {f : Finset ι → ℝ}

omit [Fintype ι] in
private theorem charge_upper
    (hs : ∀ A B, f A + f B ≤ f (A ∩ B) + f (A ∪ B))
    (F : ℕ → Finset ι) (S : Finset ι) (i : ι) (n : ℕ) :
    (∑ k ∈ range n, f (S ∩ F k)) - (∑ k ∈ range n, f (S.erase i ∩ F k)) ≤
      count n F i * (f S - f (S.erase i)) := by
  rw [count, ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_sub_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases h : i ∈ F k
  · have e : S.erase i ∩ (S ∩ F k) = S.erase i ∩ F k := by ext; simp
    have g : S.erase i ∪ (S ∩ F k) = S := by
      ext j; rcases eq_or_ne j i with rfl|n <;> simp [*]
      tauto
    have g' := hs (S.erase i) (S ∩ F k)
    rw [e,g] at g'
    rw [ite_eq_left h]
    linear_combination g'
  · have e : S.erase i ∩ F k = S ∩ F k := by
      ext j; rcases eq_or_ne j i with rfl|n <;> simp [*]
    rw [e,ite_eq_right h, sub_self]

private theorem charge_eq (w : ι → ℕ) (S : Finset ι) (i : ι)
    (n : ℕ) (hw : w i ≤ n) (hi : ∀ j ∈ S, w i ≤ w j) :
    (∑ k ∈ range n, f (S ∩ upper w k)) - (∑ k ∈ range n, f (S.erase i ∩ upper w k)) =
      w i * (f S - f (S.erase i)) := by
  rw [← count_upper i hw, count, ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : i ∈ upper w k
  · have g : S ⊆ upper w k := by
      simp only [upper, mem_filter, mem_univ, true_and] at h
      exact fun j hj => mem_filter.mpr ⟨mem_univ _, h.trans_le (hi _ hj)⟩
    rw [inter_eq_left.mpr g, inter_eq_left.mpr ((erase_subset _ _).trans g), ite_eq_left h]
  · have e : S.erase i ∩ upper w k = S ∩ upper w k := by
      ext j; rcases eq_or_ne j i with rfl|n <;> simp [*]
    rw [e, ite_eq_right h, sub_self]

private theorem charge
    (hm : Monotone f) (hz : f ∅ = 0)
    (hs : ∀ A B, f A + f B ≤ f (A ∩ B) + f (A ∪ B))
    (F : ℕ → Finset ι) (w v : ι → ℕ) (n q : ℕ)
    (hw : ∀ i, w i ≤ n) (hv : ∀ i, v i ≤ n)
    (h : ∀ i, count n F i + v i ≤ w i + q) (S : Finset ι) :
    (∑ k ∈ range n, f (S ∩ F k)) + (∑ k ∈ range n, f (S ∩ upper v k)) ≤
      (∑ k ∈ range n, f (S ∩ upper w k)) + q * f S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp [hz]
    obtain ⟨i,hi,p⟩ := S.exists_min_image w hne
    have hc := charge_upper hs (upper v) S i n
    rw [count_upper i (hv i)] at hc
    have g : (count n F i : ℝ) + v i ≤ w i + (q : ℝ) := by exact_mod_cast h i
    have pos := sub_nonneg.mpr (hm (show S.erase i ≤ S from erase_subset ..))
    linear_combination ih _ (erase_ssubset hi) + charge_upper hs F S i n + hc
      + mul_le_mul_of_nonneg_right g pos - charge_eq (f := f) w S i n (hw i) p

/-- One permutation pays any monotone supermodular set valuation on the
specified cuts, using its worst defect on one cut under that permutation. -/
theorem cobound_cuts (F : ℕ → Finset ι) (n q : ℕ)
    (hq : (∑ k ∈ range n, #(F k)) ≤ Fintype.card ι * q) :
    ∃ σ : Equiv.Perm ι, ∀ f : Finset ι → ℝ, Monotone f → f ∅ = 0 →
      (∀ A B, f A + f B ≤ f (A ∩ B) + f (A ∪ B)) →
      ∀ δ : ℝ, (∀ S, f (S.image σ) ≤ f S + δ) →
        (∑ k ∈ range n, f (F k)) ≤ q * f univ + n * δ := by
  have hn (i) : count n F i ≤ n :=
    (card_le_card (filter_subset ..)).trans (card_range n).le
  have sum : ∑ i, count n F i = ∑ k ∈ range n, #(F k) := by
    calc
      _ = ∑ i, ∑ k ∈ range n, if i ∈ F k then 1 else 0 := by
        simp [← sum_filter, count]
      _ = _ := by rw [sum_comm]; simp [← sum_filter]
  obtain ⟨w,σ,hw,h⟩ := cobound _ hn (sum.le.trans hq)
  refine ⟨σ,fun f hm hz hs δ hd => ?_⟩
  have g := charge hm hz hs F w (w ∘ σ) n q hw (fun _ => hw _) h univ
  simp only [univ_inter] at g
  have e k : (upper (w ∘ σ) k).image σ = upper w k := by
    ext i; obtain ⟨i,rfl⟩ := σ.surjective i; simp [upper]
  have d := sum_le_sum (s := range n) (fun k _ => hd (upper (w ∘ σ) k))
  simp only [e, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at d
  linear_combination g + d

end OAI.NumberTheory.Langlands.Law
