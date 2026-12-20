module

public import OAI.NumberTheory.RankCircuits.QPrice.Basic

/-!
# Binary sum inequality implies crude sum inequality

Conclusion as in `OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.Crude`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

private def Binary (s : Finset S) (c : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X), L.supp ⊆ s →
    ∀ t u, p.val L (t+u) ≤ max (p.val L t) (p.val L u) + ↑c

variable {I : Type} {p} {s : Finset S} {c : ℝ}

private lemma Binary.pow (h : Binary p s c) {X : Type} [Finite X] (L : Layout S X)
    (hL : L.supp ⊆ s) (t : I → X → K) {b : WithBot ℝ}
    (ht : ∀ i, p.val L (t i) ≤ b) {n : ℕ} {A : Finset I} (hA : A.card ≤ 2^n) :
    p.val L (∑ i ∈ A, t i) ≤ b + ↑(n * c) := by
  classical
  induction n generalizing A with
  | zero =>
    rw [pow_zero] at hA
    simp only [Nat.cast_zero, zero_mul, WithBot.coe_zero, add_zero]
    rcases Nat.eq_zero_or_pos A.card with he | hp
    · rw [Finset.card_eq_zero.mp he, Finset.sum_empty, p.val_zero]
      exact bot_le
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    simpa using ht i
  | succ n ih =>
    obtain ⟨B,_,hB,eB⟩ := Finset.exists_subsuperset_card_eq
      (Finset.empty_subset A) (by simp) (min_le_right (2^n) A.card)
    rw [pow_succ] at hA
    rw [← Finset.sum_sdiff hB, Nat.cast_succ, add_mul, one_mul, WithBot.coe_add,
      ← add_assoc]
    apply (h L hL ..).trans
    exact add_le_add
      (max_le (ih (by rw [Finset.card_sdiff_of_subset hB]; omega)) (ih (by omega)))
      le_rfl

lemma crude (p : QPrice S v na k) (s : Finset S) (hs : s.Nonempty) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
        L.supp ⊆ s →
        ∀ (T : I → X → K) {b : WithBot ℝ}, (∀ i, p.val L (T i) ≤ b) →
          p.val L (∑ i, T i) ≤ b + ↑(c * Real.log (Fintype.card I)) := by
  obtain ⟨c₀,h₀⟩ := p.binary s hs
  let c := max 0 c₀
  have hc : 0 ≤ c := le_max_left ..
  have h : Binary p s c :=
    fun L hL t u => (h₀ L hL t u).trans
      (add_le_add le_rfl (WithBot.coe_le_coe.mpr (le_max_right ..)))
  have pos := Real.log_pos one_lt_two
  refine ⟨2*c / Real.log 2, by positivity, ?_⟩
  intro X I _ _ L hL t b ht
  suffices ∃ n : ℕ, Fintype.card I ≤ 2^n ∧
      ↑n * Real.log 2 ≤ 2 * Real.log (Fintype.card I) by
    obtain ⟨n,hn,en⟩ := this
    apply (h.pow L hL t ht (n := n) (by simpa)).trans
    refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_right_comm _ c, mul_right_comm 2 c]
    exact mul_le_mul_of_nonneg_right en hc
  rcases lt_or_ge (Fintype.card I) 2 with hI | hI
  · refine ⟨0, by rw [pow_zero]; omega, ?_⟩
    rcases (show Fintype.card I = 0 ∨ Fintype.card I = 1 by omega) with e | e <;> simp [e]
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ Fintype.card I by omega) one_lt_two
  refine ⟨n+1,hi.le,?_⟩
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← Real.log_pow, two_mul]
  exact add_le_add (Real.log_le_log (by positivity) (by exact_mod_cast lo))
    (Real.log_le_log (by positivity) (by exact_mod_cast hI))

end OAI.NumberTheory.RankCircuits.QPrice
