module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worksheet.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Energy comparison

An endpoint upper estimate between ordered heights on a segment implies
an energy upper estimate (Paper 4, force:tail). We give a dyadic algebraic
proof requiring only midpoint subdivision, thus avoiding analysis of
regularity, measures on models, or rational approximation.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Worksheet

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Row : Type*} [Fintype Row]
  (W : Worksheet V Row)

open List (replicate)

/-- If each mixed energy term is at least `r`, so is the energy. -/
lemma le_energy {r : ℝ} {f g : V} (h : ∀ k ≤ W.d,
    r ≤ W.pay (g - f) (replicate (W.d - k) f ++ replicate k g)) :
    r ≤ W.energy f g := by
  rw [energy, le_div_iff₀ (by positivity)]
  simpa [mul_comm r] using
    (Finset.sum_le_sum (s := Finset.range (W.d + 1))
      fun k hk => h k (Nat.le_of_lt_succ <| Finset.mem_range.mp hk))

/-!
Bounding mixed second differences by `C` allows replacing any
partner by the other endpoint with cost at most `C` in the requisite
direction. After dyadic subdivision this bound quarters.
-/

private def Fee (a b : V) (C : ℝ) : Prop :=
  ∀ i j : ℕ, i + j + 1 = W.d →
  W.pay (b - a) ((b - a) :: (replicate i a ++ replicate j b)) ≤ C

private lemma of_fee {a b : V} {C : ℝ} (h : W.Fee a b C) (hC : 0 ≤ C) :
    W.pay (b - a) (replicate W.d b) ≤ W.energy a b + W.d * C := by
  rw [← sub_le_iff_le_add]
  have H (i j : ℕ) (hij : i + j = W.d) :
      W.pay (b - a) (replicate W.d b) - i * C ≤
      W.pay (b - a) (replicate i a ++ replicate j b) := by
    induction i generalizing j with
    | zero => simp [← hij]
    | succ i ih =>
        have h₁ := ih (j + 1) (by omega)
        rw [List.replicate_succ, W.pay_perm _ List.perm_middle] at h₁
        have h₂ := h i j (by omega)
        rw [W.pay_sub_cons] at h₂
        rw [List.replicate_succ, List.cons_append, Nat.cast_succ]
        linarith only [h₁, h₂]
  refine W.le_energy fun k hk => le_trans (sub_le_sub_left ?_ _) (H _ _ (by omega))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) hC

private lemma quarter {a b m : V} (hm : m = (1/2 : ℝ) • (a + b)) {C : ℝ}
    (h : W.Fee a b C) : W.Fee a m (C / 4) ∧ W.Fee m b (C / 4) := by
  let d := b - a
  have H (k i j : ℕ) (n : k + i + j + 1 = W.d) :
      W.pay d (d :: (replicate k m ++ replicate i a ++ replicate j b)) ≤ C := by
    induction k generalizing i j with
    | zero => simpa using h i j (by omega)
    | succ k ih =>
        let L := replicate k m ++ replicate i a ++ replicate j b
        have h₁ : W.pay d (a :: d :: L) ≤ C := by
          have hx := ih (i + 1) j (by omega)
          rw [List.replicate_succ, List.append_assoc, List.cons_append,
            W.pay_perm _ (List.perm_middle.cons d), ← List.append_assoc,
            W.pay_perm _ (List.Perm.swap ..)] at hx
          exact hx
        have h₂ : W.pay d (b :: d :: L) ≤ C := by
          have hx := ih i (j + 1) (by omega)
          rw [List.replicate_succ, W.pay_perm _ (List.perm_middle.cons d),
            W.pay_perm _ (List.Perm.swap ..)] at hx
          exact hx
        rw [List.replicate_succ, List.cons_append, List.cons_append,
          W.pay_perm _ (List.Perm.swap ..)]
        change W.pay d (m :: d :: L) ≤ C
        rw [hm, W.pay_smul_cons, W.pay_add_cons]
        linarith only [h₁, h₂]
  constructor
  · intro i j hij
    have hx := H j i 0 (by omega)
    rw [List.replicate_zero, List.append_nil] at hx
    rw [show m - a = (1 / 2 : ℝ) • d from by rw [hm]; dsimp [d]; module,
      W.pay_smul, W.pay_smul_cons, W.pay_perm _ (List.perm_append_comm.cons d)]
    linarith only [hx]
  · intro i j hij
    have hx := H i 0 j (by omega)
    rw [List.replicate_zero, List.append_nil] at hx
    rw [show b - m = (1 / 2 : ℝ) • d from by rw [hm]; dsimp [d]; module,
      W.pay_smul, W.pay_smul_cons]
    linarith only [hx]

private lemma has_fee (a b : V) : ∃ C, 0 ≤ C ∧ W.Fee a b C := by
  let f i := |W.pay (b - a) ((b - a) :: (replicate i a ++ replicate (W.d - i - 1) b))|
  refine ⟨∑ i ∈ Finset.range W.d, f i, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro i j hij
  rw [show j = W.d - i - 1 from by omega]
  refine le_trans (le_abs_self _) ?_
  exact Finset.single_le_sum (f := f) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))

/-- Right-endpoint estimates imply an energy estimate.

`X` can be arbitrary (e.g. rational heights on a segment). `p` need not be continuous.
`R` specifies the pairs used in subdivision; one can keep the statement local to a given
pair `x y` and its dyadic subdivision. -/
theorem le_energy_of_bounds {X : Type*} {f : X → V} {p : X → ℝ} {R : X → X → Prop}
    (mid : ∀ ⦃x y⦄, R x y →
      ∃ z, R x z ∧ R z y ∧ f z = (1 / 2 : ℝ) • (f x + f y))
    (endpoint : ∀ ⦃x y⦄, R x y →
      p y - p x ≤ W.pay (f y - f x) (replicate W.d (f y)))
    {x y} (hxy : R x y) (hv : f y - f x ∈ W.vert) :
    p y - p x ≤ W.energy (f x) (f y) := by
  have H (n : ℕ) {x y} (r : R x y) (v : f y - f x ∈ W.vert)
      {C} (c : 0 ≤ C) (h : W.Fee (f x) (f y) C) :
      (p y - p x - W.energy (f x) (f y)) * 2 ^ n ≤ W.d * C := by
    induction n generalizing x y C with
    | zero =>
        rw [pow_zero, mul_one, sub_le_iff_le_add']
        exact le_trans (endpoint r) (W.of_fee h c)
    | succ n ih =>
        obtain ⟨z, r₁, r₂, e⟩ := mid r
        have v₁ : f z - f x ∈ W.vert := by
          rw [e, show _ - f x = (1 / 2 : ℝ) • (f y - f x) from by module]
          exact W.vert.smul_mem _ v
        have v₂ : f y - f z ∈ W.vert := by
          simpa using W.vert.sub_mem v v₁
        obtain ⟨h₁, h₂⟩ := W.quarter e h
        rw [pow_succ, ← W.energy_trans v₁ v₂]
        linarith only [ih r₁ v₁ (by positivity) h₁, ih r₂ v₂ (by positivity) h₂]
  obtain ⟨C, c, h⟩ := W.has_fee (f x) (f y)
  by_contra! hc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (W.d * C / (p y - p x - W.energy (f x) (f y))) (show (1 : ℝ) < 2 from by norm_num)
  exact not_lt_of_ge (H n hxy hv c h) ((div_lt_iff₀' (sub_pos.mpr hc)).mp hn)

end OAI.NumberTheory.Langlands.LatticeModifications.Worksheet
