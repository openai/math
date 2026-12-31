module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Good.Spread
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Reflection inequalities

M (= refund mass), through a room with slope K. Assumes homogeneity
of degree n (or bounded by such a law). s playthrough is the shrinkage.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Good

variable {b : Buffet} (g : b.Good)
include g

lemma power : b.δ * b.B^b.n = b.B⁻¹ := by
  rw [Buffet.δ,pow_succ',inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ g.B.ne'),mul_one]

lemma gap : b.δ * b.D = b.B^b.n * b.B^3 := by
  rw [Buffet.δ,Buffet.D,show 2*b.n+4=b.n+1+(b.n+3) by omega,pow_add b.B,
    inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ g.B.ne'),pow_add]

lemma waste : b.τ * b.D * b.B = b.B⁻¹ := by
  rw [Buffet.τ,Buffet.D,mul_assoc,← pow_succ,show 2*b.n+6=2*b.n+4+1+1 by omega,
    pow_succ',inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ g.B.ne'),mul_one]

variable {e R ρ : ℝ}

lemma shed (h : 0 < ρ) (e0 : 0 ≤ e) {m}
    (mass : m ≤ b.B^b.n * R)
    (grow : b.trim * R ≤ b.B^3 * (b.hot * e)) :
    b.floor ρ * m ≤ b.long ρ * e := by
  rw [long]
  refine (mul_le_mul_of_nonneg_left mass (g.floor h).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (g.fee_low h) g.depth.le) e0)
  calc
    _ = (ρ * b.B * b.B^b.n) * (b.trim * R) := by rw [Buffet.floor]; ring
    _ ≤ (ρ * b.B * b.B^b.n) * (b.B^3 * (b.hot * e)) :=
      mul_le_mul_of_nonneg_left grow (mul_pos (mul_pos h g.B) (pow_pos g.B _)).le
    _ = _ := by rw [mul_assoc (ρ * b.B),← mul_assoc (_^_),← g.gap]; ring

lemma reflux {m m'}
    (pos : 0 ≤ m)
    (mass : m ≤ b.B^b.n * R)
    (infl : (1-b.δ)^b.n * m ≤ m')
    (grow : b.n * (b.B⁻¹ * R) ≤ e) :
    m-m' ≤ e := by
  have bern : 1-b.n*b.δ ≤ (1-b.δ)^b.n := by
    rw [sub_eq_add_neg, ← mul_neg]
    exact one_add_mul_le_pow (by linarith only [g.tiny]) _
  have cut := (mul_le_mul_of_nonneg_right bern pos).trans infl
  rw [sub_mul,one_mul] at cut
  refine (sub_le_comm.mp cut).trans ((mul_le_mul_of_nonneg_left mass
    (mul_nonneg (Nat.cast_nonneg _) g.δ.le)).trans ?_)
  rw [mul_assoc,← mul_assoc b.δ,g.power]
  exact grow

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Good
