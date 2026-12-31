module

public import OAI.NumberTheory.Langlands.NFlag.Cell
import Mathlib.Algebra.QuadraticDiscriminant

/-! # L¹ distance and displacement tails -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

open Finset

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  {n : ℕ} (F G : NFlag n L)

def d1 : ℝ :=
  ∑ i ∈ range n, rdist (F.ge (i+1)) (G.ge (i+1))

theorem d1_nonneg : 0 ≤ F.d1 G := sum_nonneg fun _ _ => rdist_nonneg ..

theorem d1_comm : F.d1 G = G.d1 F := by simp [d1, rdist_comm]

theorem d1_triangle (H : NFlag n L) :
    F.d1 H ≤ F.d1 G + G.d1 H := by
  rw [d1, d1, d1, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => rdist_triangle ..

theorem eval_min_score :
    F.eval G (fun i j => (min i j : ℕ)) =
      ∑ k ∈ range n, mass (F.ge (k+1) ⊓ G.ge (k+1)) := by
  simp_rw [← eval_tail, ← eval_sum]
  refine eval_congr _ _ fun i hi j _ _ => ?_
  rw [← sum_filter, show ((range n).filter fun k => k+1 ≤ i ∧ k+1 ≤ j) = range (min i j) by
    ext; simp; omega]
  simp

theorem eval_abs_sub :
    F.eval G (fun i j => |(i : ℝ) - j|) = F.d1 G := by
  have h (i j : ℕ) : |(i : ℝ) - j| =
      ((i : ℝ) - min i j) + ((j : ℝ) - min i j) := by
    rw [Nat.cast_min]
    rcases le_total (i : ℝ) j with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  simp_rw [h, eval_add, eval_sub, eval_min_score, eval_score]
  rw [eval_comm, eval_score, tr, tr, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [d1, rdist, gap, mass, inf_comm]
  congr 1; ext; ring

/-- The RMS bounds the mean. -/
theorem d1_sq_le : (F.d1 G)^2 ≤ mass (⊤ : L) * F.cost G := by
  let a := F.d1 G
  let M := mass (⊤ : L)
  have h (t : ℝ) : 0 ≤ M * t^2 - (2*t) * a + F.cost G := by
    unfold M a
    rw [← eval_abs_sub, ← eval_sq_sub, ← eval_const F G, ← eval_mul,
      ← eval_sub, ← eval_add]
    exact eval_nonneg _ _ fun i j => by
      nlinarith [sq_abs ((i : ℝ) - j), sq_nonneg (t - |(i : ℝ) - j|)]
  have hd : discrim M (-2*a) (F.cost G) ≤ 0 :=
    discrim_le_zero fun t => by linarith only [h t]
  unfold discrim at hd
  change a ^ 2 ≤ M * _
  linarith only [hd]

/-- If `F` sits below `G` to within a bounded score loss off one common
exceptional set, the law of excessive loss is bounded by its mass.
There is **no** loss here proportional to the number of levels. -/
theorem tail_le (k : ℕ) (u : L) (h : ∀ j, F.ge (j+k) ≤ G.ge j ⊔ u) :
    F.eval G (fun i j => if j+k < i then 1 else 0) ≤ mass u := by
  rw [eval_comm]
  simp only [eval, mul_ite, mul_one, mul_zero]
  apply le_trans (b := ∑ j ∈ range (n+1),
    (mass (G.ge j ⊓ u) - mass (G.ge (j+1) ⊓ u)))
  · refine sum_le_sum fun j _ => ?_
    simp_rw [show ∀ i : ℕ, j+k < i ↔ j+1+k ≤ i by intro; omega]
    rw [cell_tail_right]
    apply le_trans (mass_inc_inf_mono (G.anti j.le_succ) (h (j+1)))
    have hg : G.ge (j+1) ≤ G.ge j := G.anti j.le_succ
    rw [inf_eq_left.mpr (show G.ge (j+1) ≤ _ from le_sup_left)]
    have e := mass_sup_add_inf (G.ge j) (G.ge (j+1) ⊔ u)
    rw [← sup_assoc, sup_eq_left.mpr hg] at e
    linarith only [e, mass_sup_add_inf (G.ge j) u, mass_sup_add_inf (G.ge (j+1)) u]
  · rw [sum_range_sub' (fun j => mass (G.ge j ⊓ u))]
    simp

theorem score_le (k : ℕ) (h : ∀ j, F.ge (j+k) ≤ G.ge j)
    (i j : ℕ) (p : 0 < F.cell G i j) : i ≤ j+k := by
  by_contra! hlt
  have hi : F.ge i ≤ G.ge (j+1) := (F.anti (by omega : j+1+k ≤ i)).trans (h _)
  have hi' := (F.anti i.le_succ).trans hi
  have hj := G.anti j.le_succ
  rw [cell, inf_eq_left.mpr hi, inf_eq_left.mpr hi',
    inf_eq_left.mpr (hi.trans hj), inf_eq_left.mpr (hi'.trans hj), sub_self] at p
  exact lt_irrefl _ p

theorem tr_le (k : ℕ) (h : ∀ j, F.ge (j+k) ≤ G.ge j) :
    F.tr ≤ G.tr + mass (⊤ : L) * k := by
  rw [← eval_score F G, ← eval_score G F, ← eval_const F G, eval_comm G, ← eval_add]
  exact eval_mono_cell _ _ fun i _ j _ p => by exact_mod_cast F.score_le G k h i j p

theorem cost_le (k : ℕ)
    (h : ∀ j, F.ge (j+k) ≤ G.ge j)
    (h' : ∀ i, G.ge (i+k) ≤ F.ge i) :
    F.cost G ≤ mass (⊤ : L) * (k : ℝ)^2 := by
  rw [← eval_sq_sub, ← eval_const F G]
  refine eval_mono_cell _ _ fun i _ j _ p => ?_
  have h₁ : (i : ℝ) ≤ j+k := by exact_mod_cast F.score_le G k h i j p
  rw [cell_comm] at p
  have h₂ : (j : ℝ) ≤ i+k := by exact_mod_cast G.score_le F k h' j i p
  exact sq_le_sq' (by linarith only [h₂]) (by linarith only [h₁])

theorem d2_le (k : ℕ)
    (h : ∀ j, F.ge (j+k) ≤ G.ge j)
    (h' : ∀ i, G.ge (i+k) ≤ F.ge i) :
    F.d2 G ≤ Real.sqrt (mass (⊤ : L)) * k := by
  have := Real.sqrt_le_sqrt (F.cost_le G k h h')
  rwa [Real.sqrt_mul (mass_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at this

end OAI.NumberTheory.Langlands.NFlag

