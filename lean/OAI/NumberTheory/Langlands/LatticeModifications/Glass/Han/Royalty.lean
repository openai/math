module

import Mathlib.Algebra.BigOperators.Field

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han.Shear
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Royalty amortized on blocks

Pressure royalty bound in a lattice window.
The grid layer index determines every side count.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han

set_option autoImplicit false

open Finset Filter
open scoped Topology

/-- Score at layer i=0,1,... -/
def score (δ : ℝ) (i : ℕ) := (i + 1 : ℝ) * δ

lemma score_pos {δ : ℝ} (hd : 0 < δ) (i : ℕ) : 0 < score δ i :=
  mul_pos (by positivity) hd

/-- Credit call gain G when dropping from score+δ to score.
Multiply by the d-th power of score. -/
def royalty (n d : ℕ) (δ : ℝ) (G : ℝ → ℝ) :=
  ∑ i ∈ range n, score δ i ^ d * (G (score δ i) - G (score δ (i + 1)))

lemma royalty_div (n d : ℕ) (δ : ℝ) (G : ℝ → ℝ) (z : ℝ) :
    royalty n d δ (fun t => G t / z) = royalty n d δ G / z := by
  simp [royalty, sum_div, ← sub_div, ← mul_div_assoc]

lemma royalty_tendsto {J : Type*} {l : Filter J} (n d : ℕ) {δ : ℝ} (hd : 0 < δ)
    {G : J → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ t > 0, Tendsto (fun j => G j t) l (𝓝 (g t))) :
    Tendsto (fun j => royalty n d δ (G j)) l (𝓝 (royalty n d δ g)) :=
  tendsto_finsetSum _ fun _ _ => tendsto_const_nhds.mul
    ((h _ (score_pos hd _)).sub (h _ (score_pos hd _)))

/-- Common multiple times mesh size. Billing a side slot of
ratio z / scale is enough for incoming side-cost z.
A layer i gets blocks of total ratio z / score_i. -/
def scale (n : ℕ) (δ : ℝ) := (n + 1).factorial * δ

lemma scale_pos (n : ℕ) {δ : ℝ} (hd : 0 < δ) : 0 < scale n δ :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hd

def blocks (n i : ℕ) := (n + 1).factorial / (i + 1)

lemma blocks_score {i n : ℕ} (hi : i ≤ n) (δ : ℝ) :
    blocks n i * score δ i = scale n δ := by
  have dvd : i + 1 ∣ (n + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  unfold scale score blocks
  rw [← mul_assoc, ← (Nat.cast_one (R := ℝ)), ← Nat.cast_add, ← Nat.cast_mul, Nat.div_mul_cancel dvd]

lemma blocks_pos {i n : ℕ} (hi : i ≤ n) : 0 < blocks n i := by
  refine Nat.div_pos ?_ (by omega)
  exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by omega) (by omega))

lemma blocks_thin (n i : ℕ) : blocks n (i + 1) ≤ blocks n i :=
  Nat.div_le_div_left (by omega) (by omega)

/-- Use a grid where the launch coupons have been bought group by group,
charging cost only against a reference denominator Q. At layer i,
blocks surviving per axis: blocks n i.
-/
theorem royalty_le {X : Type*} [DecidableEq X] [Fintype X]
    {α : Type*} [Lattice α] [OrderBot α] [Ranked α]
    (n : ℕ) (Q : α) (D : ℝ → α) (U : (X → ℕ) → α)
    {δ : ℝ} (hd : 0 < δ) (c : ℝ)
    (cover : ∀ i < n, ∀ s : X → Finset ℕ, (∀ x, #(s x) = blocks n i) →
      D (score δ i) ≤ (Fintype.piFinset s).sup U)
    (cost : ∀ y, gap (U y) Q ≤ c / scale n δ ^ Fintype.card X) :
    royalty n (Fintype.card X) δ (fun t => gap (D t) Q) ≤ c := by
  let P i := D (score δ i) ⊔ Q
  have h := telescope n P U (blocks n) _
    (fun _ => blocks_pos) (fun _ _ => blocks_thin ..)
    (fun i hi s card =>
      sup_le ((cover i hi s card).trans le_sup_left) (le_sup_right.trans le_sup_right))
    (fun y => (gap_anti_right le_sup_right _).trans (cost y))
  rw [le_div_iff₀ (pow_pos (scale_pos n hd) _), sum_mul] at h
  refine le_of_eq_of_le (sum_congr rfl ?_) h
  intro i hi
  dsimp only
  rw [gap_eq, gap_eq, sub_sub_sub_cancel_right,
    ← blocks_score (mem_range.mp hi).le, mul_pow, ← mul_assoc, div_mul_cancel₀,
    mul_comm]
  exact pow_ne_zero _ (Nat.cast_pos.mpr (blocks_pos (mem_range.mp hi).le)).ne'

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han
