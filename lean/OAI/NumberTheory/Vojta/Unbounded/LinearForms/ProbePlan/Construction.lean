module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Factorization
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Digits
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Padding

/-!
# Finding a plan

Common integer polynomials for digit recovery depending only on
lengths. `Factored.m` gives the budget to determine lengths. We
slightly pad the amount per digit to absorb rounding in the total
degree budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open Fintype (card)
open Real NumberField MvPolynomial
open OAI.NumberTheory.Transcendence.Arith Gauge
open OAI.NumberTheory.ABC.Rational.Probes.Digits

variable {α β γ τ K : Type} [Fintype τ] {E k : ℕ}

abbrev Axis (τ : Type) (k : ℕ) := Option (τ × Fin k)

/-- Allowed lengths (one per factor). -/
abbrev Lengths (k : ℕ) (r : τ → γ → ℕ) :=
  {len : τ → Fin (k + 1) // (∀ e, 0 < (len e).val) ∧ (∀ j, ∑ e, r e j * (len e).val ≤ k)}

variable {r : τ → γ → ℕ}

def make (idx : β → α → γ) (hr : ∀ e j, r e j ≤ E)
    (len : Lengths k r) : ProbePlan idx τ (Axis τ k) E k where
  mult := r
  mult_le := hr
  len e := (len.val e).val
  len_pos := len.prop.1
  budget := len.prop.2
  g e := poly none fun i : Fin (len.val e).val =>
    some (e, i.castLE (Nat.le_of_lt_succ (len.val e).isLt))
  deg _ := degree ..

variable [Fintype γ] [Field K] [NumberField K]
    {a : γ → K} {C H : ℝ}

private lemma choose_lengths (A : Factored E C a r) (hr : ∀ e j, r e j ≤ E)
    (huse : ∀ e, ∃ j, 0 < r e j) (hE : 0 < E) (hk : 0 < k)
    (hroom : (E + 1) * (card τ * E) ≤ k) (hH : 0 < H) (hHt : projectiveHeight a = H) :
    ∃ L : Lengths k r, ∀ e, A.m e ≤ (L.val e).val * pad E k H 1 := by
  have hpad : 0 < pad E k H 1 := by unfold pad; positivity
  let len (e) := ⌊A.m e / pad E k H 1⌋₊ + 1
  have budget (j) : ∑ e, r e j * len e ≤ k := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
    calc
      _ ≤ ∑ e, (r e j * A.m e / pad E k H 1 + E) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Nat.cast_mul, Nat.cast_add_one, mul_add, mul_one, mul_div_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (Nat.floor_le (div_nonneg (A.nonneg e) hpad.le)) (by positivity))
          (Nat.cast_le.mpr (hr e j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, A.budget, hHt, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        exact room hH hE (by exact_mod_cast hroom)
  have hlen (e) : len e < k + 1 := by
    obtain ⟨j, hj⟩ := huse e
    apply Nat.lt_succ_of_le
    refine (Nat.le_mul_of_pos_left _ hj).trans (le_trans ?_ (budget j))
    exact Finset.single_le_sum (f := fun e => r e j * len e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
  refine ⟨⟨fun e => ⟨len e, hlen e⟩, fun _ => Nat.succ_pos _, budget⟩, fun e => ?_⟩
  change _ ≤ (len e : ℝ) * _
  rw [← div_le_iff₀ hpad, Nat.cast_add_one]
  exact (Nat.lt_floor_add_one _).le

/-- Digit encoding from a suitable factorization. The plan
belongs to the finite range of `make idx hr`. -/
lemma digits (idx : β → α → γ) (A : Factored E C a r) (hr : ∀ e j, r e j ≤ E)
    (huse : ∀ e, ∃ j, 0 < r e j) (hE : 0 < E) (hk : 0 < k)
    (hroom : (E + 1) * (card τ * E) ≤ k) (hH : 0 < H) (hHt : projectiveHeight a = H)
    (hC : 1 ≤ C) (hslack : C * fieldLoss K ≤ slack E k H) :
    ∃ F ∈ Set.range (make (k := k) idx hr), ∃ z : Axis τ k → 𝓞 K,
      (∃ c : K, c ≠ 0 ∧ ∀ j, (F.val z j).val = c * a j) ∧ F.Matches a H z := by
  obtain ⟨L, hL⟩ := choose_lengths A hr huse hE hk hroom hH hHt
  let F := make idx hr L
  let y (e) : 𝓞 K := ⟨A.g e, A.integral e⟩
  have hlen (e) : A.m e + C * fieldLoss K ≤ F.len e * pad E k H 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pad_step hH.le (i := 1) (by norm_num)) (by positivity))
    rw [mul_add]
    exact add_le_add (hL e) (hslack.trans (le_mul_of_one_le_left (slack_nonneg hH.le)
      (Nat.one_le_cast.mpr (F.len_pos _))))
  have hy (e) (v : InfinitePlace K) : v (y e : K) ≤ exp (F.len e * pad E k H 2) := by
    obtain ⟨D, hD, h⟩ := A.factors (.inf v)
    refine (h e).trans (exp_le_exp.mpr ?_)
    rw [arch_eq (Place.isInf_inf _)]
    exact (sub_le_self _ (hD.nonneg e)).trans (hlen e)
  have hh : 0 ≤ pad E k H 2 := pad_nonneg hH.le (by norm_num)
  choose d hd hsmall using fun e => to_digits (F.len_pos e) hh (y e) (hy e)
  let z : Axis τ k → 𝓞 K := fun
    | none => base (pad E k H 2)
    | some (e, i) => d e i
  have hzy (e) : aeval z (F.g e) = y e := by
    simp [F, make, poly, z]
    exact hd e
  refine ⟨F, Set.mem_range_self _, z, ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, hc'⟩ := A.exact
    exact ⟨c, hc, fun j => by
      simp only [val, ProbePlan.a, map_prod, map_pow, hzy]
      exact hc' j⟩
  · have hbound : exp (pad E k H 2 + fieldLoss K) ≤ exp (pad E k H 3) := by
      rw [exp_le_exp]
      apply le_trans _ (pad_step hH.le (i := 2) (by norm_num))
      exact add_le_add le_rfl (le_trans (le_mul_of_one_le_left
        (by linarith [fieldLoss_ge K]) hC) hslack)
    rintro (_|⟨e, i⟩) v
    · simpa [z] using (base_bound hh v).trans hbound
    · exact (hsmall e i v).trans hbound
  · intro v
    obtain ⟨D, hD, h⟩ := A.factors v
    refine ⟨D, hD, fun e => ?_⟩
    rw [hzy]
    refine (h e).trans ?_
    gcongr
    exact hlen e

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
