module

public import OAI.NumberTheory.Langlands.FinLaw.TV
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Small-list translation to nearly uniform

Given a finite group law with atom bound `B`, and positive `n`, average some
`n` translates to obtain a law differing from uniform in TV at most
`sqrt(card * B / n)`. L² averaging as in Paper 8 thermal, but recursively
choosing the translations rather than total expectation over a random list.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Spread

open FinLaw

section

variable {A : Type*} [Fintype A]

private lemma step (u : A → A → ℝ) (hz : ∀ x, ∑ d, u d x = 0) (r : A → ℝ)
    [Nonempty A] : ∃ d, ∑ x, u d x * r x ≤ 0 := by
  by_contra! h
  have hp := Finset.sum_pos (s := Finset.univ) (fun d _ => h d) Finset.univ_nonempty
  rw [Finset.sum_comm] at hp
  simp only [← Finset.sum_mul, hz, zero_mul, Finset.sum_const_zero] at hp
  exact hp.false

private lemma list [Nonempty A] (u : A → A → ℝ) (hz : ∀ x, ∑ d, u d x = 0)
    {B : ℝ} (hb : ∀ d, ∑ x, u d x ^ 2 ≤ B) (n : ℕ) :
    ∃ f : Fin n → A, ∑ x, (∑ i, u (f i) x)^2 ≤ n * B := by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨d,hd⟩ := step u hz (fun x => ∑ i, u (f i) x)
    refine ⟨Fin.cons d f, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sq,
      mul_assoc, Finset.sum_add_distrib, Nat.cast_succ]
    rw [← Finset.mul_sum]
    linear_combination hf + 2 * hd + hb d

private lemma tv_sq (p q : FinLaw A) :
    p.tv q ^ 2 ≤ Nat.card A * ∑ x, (p x - q x)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1)
    (fun x => |p x - q x|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one, sq_abs] at h
  refine le_trans ?_ h
  rw [tv_univ, div_pow]
  exact div_le_self (sq_nonneg _) (by norm_num)

private lemma variance_unif (p : FinLaw A) [Nonempty A] {B : ℝ} (h : ∀ x, p x ≤ B) :
    ∑ x, (p x - unif A x)^2 ≤ B := by
  have h₁ : ∑ x, p x ^ 2 ≤ B := by
    calc
      _ ≤ ∑ x, p x * B :=
        Finset.sum_le_sum fun x _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (h x) (p.nonneg x)
      _ = B := by rw [← Finset.sum_mul, p.sum_one_univ, one_mul]
  let c := (Nat.card A : ℝ)⁻¹
  have h₂ : ∑ x, unif A x ^ 2 = c :=
    calc
      _ = ∑ x, unif A x * c := Finset.sum_congr rfl fun _ _ => sq _
      _ = c := by rw [← Finset.sum_mul, sum_one_univ, one_mul]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, h₂]
  change ∑ x, p x ^ 2 - (∑ x, 2 * p x * c) + c ≤ B
  rw [← Finset.sum_mul, ← Finset.mul_sum, p.sum_one_univ]
  have hc : 0 ≤ c := by unfold c; positivity
  linear_combination h₁ + hc

end

variable {A : Type*} [AddGroup A]

/-- Average translates. -/
@[expose]
public def mix (p : FinLaw A) {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → A) : FinLaw A :=
  (unif ι).bind fun i => p.map (· + f i)

public theorem exists_mix [Finite A] (p : FinLaw A) {B : ℝ} (h : ∀ x, p x ≤ B)
    (n : ℕ) [NeZero n] :
    ∃ f : Fin n → A, (mix p f).tv (unif A) ≤ √(Nat.card A * B / n) := by
  let := Fintype.ofFinite A
  let P (d : A) := p.map (· + d)
  have Pe d x : P d x = p (x - d) := by
    simpa [sub_eq_add_neg] using map_equiv_apply p (Equiv.addRight d) x
  let u d x := P d x - unif A x
  have hz x : ∑ d, u d x = 0 := by
    have h₁ : ∑ d, p (x - d) = 1 :=
      ((Equiv.subLeft x).sum_comp p).trans p.sum_one_univ
    have h₂ : ∑ _ : A, unif A x = 1 := (unif A).sum_one_univ
    simp only [u, Pe, Finset.sum_sub_distrib, h₁, h₂, sub_self]
  have hb d : ∑ x, u d x ^ 2 ≤ B :=
    variance_unif (P d) (fun x => by rw [Pe]; exact h _)
  obtain ⟨f,hf⟩ := list u hz hb n
  refine ⟨f, Real.le_sqrt_of_sq_le ((tv_sq ..).trans ?_)⟩
  have e x : mix p f x - unif A x = (∑ i, u (f i) x) / n := by
    have he : mix p f x - unif A x = (unif (Fin n)).expect (fun i => u (f i) x) := by
      unfold u
      rw [expect_sub, expect_const]; rfl
    rw [he, expect_unif, Nat.card_fin, div_eq_inv_mul]
  simp only [e, div_pow]
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, sq (n : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀' hn).mpr hf) hn.le

end OAI.NumberTheory.Langlands.Noise.Spread
