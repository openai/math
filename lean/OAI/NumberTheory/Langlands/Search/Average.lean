module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic

/-!
# Uniform averages and indicator weights

Small helpers for the finite populations used throughout the mesh and scheduling
arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {f g : ι → ℝ}

lemma avg_congr (h : ∀ i, f i = g i) : 𝔼 i, f i = 𝔼 i, g i :=
  Finset.expect_congr rfl fun i _ => h i

lemma avg_mono (h : ∀ i, f i ≤ g i) : 𝔼 i, f i ≤ 𝔼 i, g i :=
  Finset.expect_le_expect fun i _ => h i

lemma avg_nonneg (h : ∀ i, 0 ≤ f i) : 0 ≤ 𝔼 i, f i :=
  Finset.expect_nonneg fun i _ => h i

lemma avg_le [Nonempty ι] {a : ℝ} (h : ∀ i, f i ≤ a) : 𝔼 i, f i ≤ a :=
  Finset.expect_le Finset.univ_nonempty fun i _ => h i

lemma le_avg [Nonempty ι] {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ 𝔼 i, f i :=
  Finset.le_expect Finset.univ_nonempty fun i _ => h i

lemma avg_prod (f : ι × κ → ℝ) :
    𝔼 p, f p = 𝔼 i, 𝔼 j, f (i, j) := by
  simpa using Finset.expect_product Finset.univ Finset.univ f

lemma avg_comp (e : κ ≃ ι) (f : ι → ℝ) :
    𝔼 i, f (e i) = 𝔼 i, f i := Fintype.expect_equiv e _ _ fun _ => rfl

section Pi

open Function

variable [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Average the `i`-th coordinate afresh inside the average on the product. -/
lemma avg_update (f : (∀ i, X i) → ℝ) (i : ι) [Nonempty (X i)] :
    𝔼 x, 𝔼 y, f (update x i y) = 𝔼 x, f x := by
  let swap (p : (∀ i, X i) × X i) := (update p.1 i p.2, p.1 i)
  have inv : Involutive swap := by
    intro p
    simp [swap]
  have e := avg_comp inv.toPerm (fun p => f p.1)
  rw [avg_prod, avg_prod] at e
  simp only [Fintype.expect_const] at e
  exact e

lemma avg_eval [∀ i, Nonempty (X i)] (i : ι) (f : X i → ℝ) :
    𝔼 x : (∀ i, X i), f (x i) = 𝔼 y, f y := by
  rw [← avg_update _ i]
  simp only [update_self, Fintype.expect_const]

/-- Factoring an average when the only dependence on one coordinate is through
a multiplicative weight. -/
lemma avg_factor (i : ι) [Nonempty (X i)] (w : X i → ℝ)
    {f : (∀ i, X i) → ℝ} (h : ∀ x y, f (update x i y) = f x) :
    𝔼 x, w (x i) * f x = (𝔼 y, w y) * 𝔼 x, f x := by
  rw [← avg_update _ i, Finset.mul_expect]
  exact avg_congr fun _ => by simp only [update_self, h, Finset.expect_mul]

end Pi

/-! Indicators, without carrying decidability instances. -/

open Classical in
def mask (P : Prop) : ℝ := if P then 1 else 0

variable {P Q : Prop}

lemma mask_pos (h : P) : mask P = 1 := ite_eq_left h

lemma mask_neg (h : ¬P) : mask P = 0 := ite_eq_right h

lemma mask_nonneg (P : Prop) : 0 ≤ mask P := by
  unfold mask
  split <;> simp

lemma mask_le_one (P : Prop) : mask P ≤ 1 := by
  unfold mask
  split <;> simp

@[simp] lemma mask_true : mask True = 1 := mask_pos trivial
@[simp] lemma mask_false : mask False = 0 := mask_neg not_false

@[simp] lemma mask_mul_self (P : Prop) : mask P * mask P = mask P := by
  by_cases h : P <;> simp [h]

lemma mask_and (P Q : Prop) : mask (P ∧ Q) = mask P * mask Q := by
  by_cases h : P <;> simp [h]

lemma mask_not (P : Prop) : mask (¬P) = 1 - mask P := by
  by_cases h : P <;> simp [h]

lemma mask_or_le (P Q : Prop) : mask (P ∨ Q) ≤ mask P + mask Q := by
  by_cases h : P <;> simp [h, mask_nonneg]

lemma mask_mono (h : P → Q) : mask P ≤ mask Q := by
  by_cases hp : P
  · simp [hp, h hp]
  · simp [hp, mask_nonneg]

lemma mask_congr {x y : ℝ} (h : P → x = y) : mask P * x = mask P * y := by
  by_cases hp : P
  · rw [h hp]
  · simp [hp]

lemma mask_mul_le {x y : ℝ} (h : P → x ≤ y) : mask P * x ≤ mask P * y := by
  by_cases hp : P
  · simpa [hp] using h hp
  · simp [hp]

lemma mask_mul (P : Prop) [Decidable P] (x : ℝ) :
    mask P * x = if P then x else 0 := by
  by_cases h : P <;> simp [h]

lemma mask_exists_le (P : ι → Prop) :
    mask (∃ i, P i) ≤ ∑ i, mask (P i) := by
  by_cases h : ∃ i, P i
  · obtain ⟨i, hi⟩ := h
    exact (mask_mono (fun _ => hi)).trans
      (Finset.single_le_sum (fun _ _ => mask_nonneg _) (Finset.mem_univ i))
  · rw [mask_neg h]
    exact Finset.sum_nonneg fun _ _ => mask_nonneg _

lemma sum_mask (s : Finset ι) (f : ι → ℝ) :
    ∑ i, mask (i ∈ s) * f i = ∑ i ∈ s, f i := by
  classical
  simp [mask_mul]

lemma avg_mask (s : Finset ι) :
    𝔼 i, mask (i ∈ s) = s.card / (Fintype.card ι : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  simpa using sum_mask s (fun _ => 1)

end OAI.NumberTheory.Langlands.Search
