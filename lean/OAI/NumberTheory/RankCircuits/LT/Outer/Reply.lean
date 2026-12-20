module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Skein

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

/-- Algebraic alphabet for possible traces. -/
def alphabet : Set ℂ :=
  {2, -2, 0, 1, -1} ∪ {y | y^2 = -2}

namespace Oct

variable (o : Oct)

/-- Reply at a good place, local trace `y`; Frobenius `g`,
central Satake parameter `d`. -/
structure Reply (g : GQ) (d y : ℂ) : Prop where
  raw : g ∈ o.quats → y = o.tr g
  cube : g ∈ inside → g ∉ o.quats → y ^ 3 - 3*y = o.tr (g^3)
  square : g ∉ inside → y ^ 2 - 2*d = o.tr (g^2)

variable {o} {g : GQ} {y : ℂ}

/-- If center trivial, a large component outside. -/
lemma Reply.large (r : o.Reply g 1 y) (h : g ∉ inside) : 2 ≤ ‖y‖^2 := by
  have s := sub_eq_iff_eq_add.mp (r.square h)
  rw [← norm_pow,s]
  rcases o.square_cases h with e|q
  · rw [o.tr_scalar_one e]; norm_num
  · rw [o.tr_quarter q]; norm_num

private lemma cube_pos (y : ℂ) (e : y^3 - 3*y = 2) : y = 2 ∨ y = -1 := by
  rw [← add_eq_zero_iff_eq_neg, ← sub_eq_zero, ← pow_eq_zero_iff (n := 2) (by decide)
    (a := y+1), ← mul_eq_zero]
  linear_combination e

lemma Reply.mem (r : o.Reply g (sign g) y) : y ∈ alphabet := by
  simp only [alphabet,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  by_cases h : g ∈ inside
  · left
    by_cases q : g ∈ o.quats
    · rw [r.raw q]
      rcases o.quats_cases q with (e|e)|p
      · simp [o.tr_scalar_one e]
      · simp [o.tr_scalar_neg e]
      · simp [o.tr_quarter p]
    have t := r.cube h q
    rcases o.cube_scalar h q with e|e
    · rw [o.tr_scalar_one e] at t
      rcases cube_pos y t with rfl|rfl <;> simp
    · rw [o.tr_scalar_neg e] at t
      rcases cube_pos (-y) (by linear_combination -t) with y'|y'
      · simp [neg_eq_iff_eq_neg.mp y']
      · simp [neg_inj.mp y']
  have t := r.square h
  rw [sign_out h] at t
  rcases o.square_cases h with e|p
  · rw [o.tr_scalar_one e] at t
    have : y^2 = 0 := by linear_combination t
    simp [sq_eq_zero_iff.mp this]
  · rw [o.tr_quarter p] at t
    right; linear_combination t

end Oct

end OAI.NumberTheory.RankCircuits.LT.Outer
