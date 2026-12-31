module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
-- Need public Filter
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Probability estimates on finite tuples
-/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped BigOperators
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random

variable {J K Ω : Type} [Fintype Ω]

open Classical in
def bad (p : Prop) : ℝ := if p then 0 else 1

lemma bad_true {p : Prop} (hp : p) : bad p = 0 := ite_eq_left hp

lemma bad_false {p : Prop} (hp : ¬p) : bad p = 1 := ite_eq_right hp

lemma bad_nn (p : Prop) : 0 ≤ bad p := by unfold bad; split <;> simp

def fail (p : Ω → Prop) : ℝ := 𝔼 ω, bad (p ω)

lemma fail_imp {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : fail q ≤ fail p := by
  refine expect_le_expect fun ω _ ↦ ?_
  by_cases hq : q ω
  · exact (bad_true hq).trans_le (bad_nn _)
  · rw [bad_false hq, bad_false (mt (h ω) hq)]

lemma fail_all (s : Finset J) (p : J → Ω → Prop) :
    fail (fun ω ↦ ∀ j ∈ s, p j ω) ≤ ∑ j ∈ s, fail (p j) := by
  unfold fail; rw [← expect_sum_comm]
  refine expect_le_expect fun ω _ ↦ ?_
  by_cases h : ∀ j ∈ s, p j ω
  · exact (bad_true h).trans_le (sum_nonneg fun _ _ ↦ bad_nn _)
  rw [bad_false h]
  push Not at h
  obtain ⟨j, hj, hp⟩ := h
  rw [← bad_false hp]
  exact single_le_sum (f:=fun i ↦ bad (p i ω)) (fun _ _ ↦ bad_nn _) hj

lemma fail_and (p q : Ω → Prop) :
    fail (fun ω ↦ p ω ∧ q ω) ≤ fail p + fail q := by
  unfold fail; rw [← expect_add_distrib]
  refine expect_le_expect fun ω _ ↦ ?_
  by_cases hp : p ω <;> by_cases hq : q ω <;> simp [bad, hp, hq]

lemma fail_lt [Nonempty Ω] {p : Ω → Prop} (h : fail p < 1) : ∃ ω, p ω := by
  obtain ⟨ω, _, hω⟩ := exists_lt_of_expect_lt univ_nonempty h
  exact ⟨ω, of_not_not fun hn ↦ hω.ne (bad_false hn)⟩

variable [Fintype J] [DecidableEq J]

lemma exchange (j : J) (f : (J → Ω) → Ω → ℝ) :
    (𝔼 σ, 𝔼 y, f (update σ j y) (σ j)) = 𝔼 σ, 𝔼 y, f σ y := by
  let τ (x : (J → Ω) × Ω) := (update x.1 j x.2, x.1 j)
  have ht : Involutive τ := by intro x; simp [τ]
  rw [← expect_product', ← expect_product', univ_product_univ]
  exact Fintype.expect_bijective τ ht.bijective _ _ fun _ ↦ rfl

variable [Nonempty Ω]

lemma integrate (j : J) (f : (J → Ω) → ℝ) :
    (𝔼 σ, 𝔼 y, f (update σ j y)) = 𝔼 σ, f σ := by
  simpa only [Fintype.expect_const] using exchange j (fun σ (_ : Ω) ↦ f σ)


end OAI.NumberTheory.Langlands.FundamentalCurve.Random
end
end

open Finset Filter Function Real
open scoped BigOperators
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random

variable {J Ω : Type} [Fintype J] [DecidableEq J] [Fintype Ω] [Nonempty Ω]

private lemma single (f : Ω → ℝ) {c : ℝ} (hc : c ≤ 1)
    (hf : ∀ x y, f x - f y ≤ c) :
    (𝔼 x, exp (f x)) ≤ exp (𝔼 x, f x) * exp (c^2) := by
  set μ := 𝔼 x, f x
  have hb (x : Ω) : |f x - μ| ≤ c := by
    have : μ ≤ f x + c := expect_le univ_nonempty fun y _ ↦ by linarith [hf y x]
    have : f x - c ≤ μ := le_expect univ_nonempty fun y _ ↦ by linarith [hf x y]
    rw [abs_le]; constructor <;> linarith
  calc
    _ ≤ 𝔼 x, exp μ * ((c^2 + 1) + (f x - μ)) := expect_le_expect fun x _ ↦ by
      conv_lhs => rw [show f x = μ + (f x - μ) by ring, exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have : (f x - μ)^2 ≤ c^2 := by
        rw [← sq_abs (f x - μ)]; gcongr; exact hb x
      linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le ((hb x).trans hc))).2]
    _ = exp μ * (c^2 + 1) := by
      rw [← mul_expect, expect_add_distrib, Fintype.expect_const, expect_sub_distrib,
          Fintype.expect_const, show (𝔼 x, f x) = μ from rfl, sub_self, add_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le

private lemma tuple (s : Finset J) (f : (J → Ω) → ℝ) {c : ℝ} (hc : c ≤ 1)
    (hf : ∀ (j : J) σ ρ, (∀ i, i ≠ j → σ i = ρ i) → f σ - f ρ ≤ c)
    (hs : ∀ σ ρ, (∀ i ∈ s, σ i = ρ i) → f σ = f ρ) :
    (𝔼 σ, exp (f σ)) ≤ exp ((𝔼 σ, f σ) + s.card * c^2) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨ρ⟩ := (inferInstance : Nonempty (J → Ω))
    rw [show f = fun _ ↦ f ρ by ext; exact hs _ _ (by simp)]
    simp
  | @insert j s hj ih =>
    let g (σ) := 𝔼 y, f (update σ j y)
    have gf i σ ρ (h : ∀ k, k ≠ i → σ k = ρ k) : g σ - g ρ ≤ c := by
      unfold g; rw [← expect_sub_distrib]
      refine expect_le univ_nonempty fun y _ ↦ hf i _ _ fun k hki ↦ ?_
      by_cases hkj : k = j
      · simp [hkj]
      simp [hkj, h k hki]
    have gs σ ρ (h : ∀ i ∈ s, σ i = ρ i) : g σ = g ρ := by
      refine expect_congr rfl fun y _ ↦ hs _ _ fun i hi ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      simp [hij, h i ((mem_insert.mp hi).resolve_left hij)]
    specialize ih g gf gs
    rw [show (𝔼 σ, g σ) = _ from integrate j f] at ih
    calc
      _ = 𝔼 σ, 𝔼 y, exp (f (update σ j y)) := (integrate j (fun σ ↦ exp (f σ))).symm
      _ ≤ 𝔼 σ, exp (g σ) * exp (c^2) := expect_le_expect fun σ _ ↦
        single (fun y ↦ f (update σ j y)) hc fun _ _ ↦ hf j _ _ fun i hi ↦ by simp [hi]
      _ = (𝔼 σ, exp (g σ)) * exp (c^2) := (expect_mul _ (fun σ ↦ exp (g σ)) _).symm
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans_eq ?_
        rw [card_insert_of_notMem hj, ← exp_add]; push_cast; congr 1; ring


/-- Bounded differences, with the eventual quantifier uniform in the tuple alphabets,
function, etc. -/
public lemma tail {D c ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {J Ω : Type} [Fintype J] [DecidableEq J] [Fintype Ω] [Nonempty Ω]
      (_ : (Fintype.card J : ℝ) ≤ D * n^2)
      (f : (J → Ω) → ℝ)
      (_ : ∀ (j : J) σ ρ, (∀ i, i ≠ j → σ i = ρ i) → f σ - f ρ ≤ c),
      (n : ℝ)^k * fail (fun σ ↦ f σ ≤ (𝔼 ρ, f ρ) + ε * n^2) ≤ 1 := by
  obtain ⟨t, ht, htc, htd⟩ : ∃ t : ℝ, 0 < t ∧ t * c ≤ 1 ∧ t * (D * c^2) ≤ ε / 2 := by
    let t := min (1 / (|c|+1)) ((ε / 2) / (|D * c^2|+1))
    have ht : 0 < t := by unfold t; positivity
    refine ⟨t, ht, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (show c ≤ |c| + 1 by linarith [le_abs_self c]) ht.le).trans
        ((le_div_iff₀ (by positivity)).mp (min_le_left ..))
    · exact (mul_le_mul_of_nonneg_left
        (show D * c^2 ≤ |D * c^2| + 1 by linarith [le_abs_self (D * c^2)]) ht.le).trans
        ((le_div_iff₀ (by positivity)).mp (min_le_right ..))
  let b := t * (ε / 2)
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k b hb).comp
      tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds zero_lt_one)]
    with n hn hk
  simp only [Function.comp_apply, rpow_natCast] at hk
  intro J Ω _ _ _ _ hJ f hf
  set r := (𝔼 ρ, f ρ) + ε * n^2
  let g σ := t * (f σ - r)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hk
  calc
    _ ≤ 𝔼 σ, exp (g σ) := expect_le_expect fun σ _ ↦ by
      by_cases h : f σ ≤ r
      · rw [bad_true h]; positivity
      rw [bad_false h]; exact one_le_exp (mul_nonneg ht.le (by linarith))
    _ ≤ exp ((𝔼 σ, g σ) + (univ : Finset J).card * (t * c)^2) :=
      tuple _ g htc (fun j σ ρ h ↦ by
        dsimp [g]
        linarith only [mul_le_mul_of_nonneg_left (hf j σ ρ h) ht.le])
        (fun σ ρ h ↦ congrArg g (funext (fun i ↦ h i (mem_univ _))))
    _ ≤ _ := exp_le_exp.mpr (by
      dsimp [g]
      rw [← mul_expect, expect_sub_distrib, Fintype.expect_const]
      have hn' : (n : ℝ) ≤ n^2 := le_self_pow₀ (by exact_mod_cast hn) (by decide)
      refine le_trans ?_ (mul_le_mul_of_nonpos_left hn' (neg_nonpos.mpr hb.le))
      unfold r b
      linarith only [mul_le_mul_of_nonneg_right hJ (sq_nonneg (t * c)),
        mul_le_mul_of_nonneg_left htd (mul_nonneg ht.le (sq_nonneg (n : ℝ)))])
