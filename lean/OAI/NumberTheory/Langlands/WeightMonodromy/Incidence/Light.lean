module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Mixer
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Square
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Light weights

A row of edge weights forming a near probability distribution
(relative to some target mass), with small atoms. We normalize it.
Also a wrapper `Mixer.Pairing` for two sides with this property.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset

structure Light {J : Type*} [Fintype J] (δ m : ℝ) (w : J → ℝ) : Prop where
  pos : 0 < m
  nonneg (j) : 0 ≤ w j
  total : |(∑ j, w j) - m| ≤ δ * m
  small (j) : w j ≤ δ * m

variable {J : Type*} [Fintype J]

/-- Normalize weights. -/
def toProb (w : J → ℝ) (j : J) : ℝ := w j / ∑ k, w k

theorem sum_toProb (s : Finset J) (w : J → ℝ) :
    ∑ j ∈ s, toProb w j = (∑ j ∈ s, w j) / ∑ j, w j :=
  (sum_div ..).symm

theorem sum_toProb_mul (s : Finset J) (w f : J → ℝ) :
    ∑ j ∈ s, toProb w j * f j = (∑ j ∈ s, w j * f j) / ∑ j, w j := by
  simp only [toProb, div_mul_eq_mul_div, ← sum_div]

theorem toProb_eq {w v : J → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ j, w j = v j * c) : toProb w = toProb v := by
  funext j
  simp only [toProb, h, ← sum_mul, mul_div_mul_right _ _ hc]

namespace Light

variable {δ m : ℝ} {w : J → ℝ} (h : Light δ m w)
include h

lemma error_nonneg : 0 ≤ δ :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.total) h.pos

lemma lower : (1 - δ) * m ≤ ∑ j, w j := by
  rw [sub_mul, one_mul]
  linarith only [(abs_le.mp h.total).1]

variable (hd : δ ≤ 1 / 2)
include hd

lemma half : m ≤ 2 * ∑ j, w j := by
  have : (1/2) * m ≤ (1 - δ) * m :=
    mul_le_mul_of_nonneg_right (by linarith only [hd]) h.pos.le
  linarith only [this.trans h.lower]

lemma sum_pos : 0 < ∑ j, w j := by
  linarith only [h.half hd, h.pos]

lemma toProb_ne_zero (j : J) : toProb w j ≠ 0 ↔ w j ≠ 0 := by
  simp only [toProb, ne_eq, div_eq_zero_iff, (h.sum_pos hd).ne', or_false]

lemma sum_one : ∑ j, toProb w j = 1 := by
  rw [sum_toProb, div_self (h.sum_pos hd).ne']

lemma toProb_nonneg (j : J) : 0 ≤ toProb w j :=
  div_nonneg (h.nonneg j) (h.sum_pos hd).le

lemma toProb_le (j : J) : toProb w j ≤ 2 * δ := by
  rw [toProb, div_le_iff₀ (h.sum_pos hd), mul_comm 2, mul_assoc]
  exact (h.small j).trans (mul_le_mul_of_nonneg_left (h.half hd) h.error_nonneg)

lemma mul_mass_le (s : Finset J) :
    (∑ j ∈ s, toProb w j) * ((1 - δ) * m) ≤ ∑ j ∈ s, w j := by
  refine (mul_le_mul_of_nonneg_left h.lower (sum_nonneg fun j _ => h.toProb_nonneg hd j)).trans ?_
  rw [sum_toProb, div_mul_cancel₀ _ (h.sum_pos hd).ne']

lemma min_pair {J' : Type*} [Fintype J'] {w' : J' → ℝ} (h' : Light δ m w')
    {s : Finset J} {s' : Finset J'}
    (hs : 1 ≤ (∑ j ∈ s, toProb w j) + ∑ j ∈ s', toProb w' j) :
    (1 - δ) * m ≤ min m ((∑ j ∈ s, w j) + ∑ j ∈ s', w' j) := by
  refine le_min (mul_le_of_le_one_left h.pos.le (sub_le_self _ h.error_nonneg)) ?_
  have hp : 0 ≤ 1 - δ := by linarith only [hd]
  have := mul_le_mul_of_nonneg_right hs (mul_nonneg hp h.pos.le)
  rw [one_mul, add_mul] at this
  exact this.trans (add_le_add (h.mul_mass_le hd s) (h'.mul_mass_le hd s'))

end Light

namespace Mixer

variable {L I Ω : Type*} [Lattice L] [BoundedOrder L] [Fintype I]
variable {r : L → ℝ} {m : I → ℝ} {ε : ℝ}

/-- Comparison partner with light weights. -/
structure Pairing (M : Mixer Ω r m ε) (s : Set Ω) (V : I → L) (U : J → L) (n : J → ℝ)
    (E : I → J → L) (w : I → J → ℝ) (δ : ℝ) : Prop where
  square : Square r V m U n E w ε
  mix : M.Compatible s E w
  light (i) : Light δ (m i) (w i)

/-- Comparison partner, forgetting edges and vertex weights on the other side. -/
def Pairs (M : Mixer Ω r m ε) (s : Set Ω) (V : I → L) (U : J → L)
    (w : I → J → ℝ) (δ : ℝ) : Prop :=
  ∃ n E, M.Pairing s V U n E w δ

theorem Pairing.pairs {M : Mixer Ω r m ε} {s : Set Ω} {V : I → L} {U : J → L} {n : J → ℝ}
    {E : I → J → L} {w : I → J → ℝ} {δ : ℝ}
    (h : M.Pairing s V U n E w δ) : M.Pairs s V U w δ :=
  ⟨_, _, h⟩

end Mixer

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
