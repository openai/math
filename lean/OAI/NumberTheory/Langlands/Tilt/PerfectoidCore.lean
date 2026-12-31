module

public import OAI.NumberTheory.Langlands.UnitBall
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Tilt of a Banach algebra

We construct the tilt of a Banach algebra over `ℚ_[p]`, assuming an
ultrametric and power-multiplicative norm, *without* requiring perfectoidness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands
open Filter Topology

/-- Compatible sequences of p-power roots. Multiplication is pointwise; addition
is not. See `Tilt.tendsto_pow_add`. -/
public structure Tilt (p : ℕ) [Fact p.Prime] (A : Type*) [NormedCommRing A]
    [NormedAlgebra ℚ_[p] A] where
  val : ℕ → A
  val_pow_p : ∀ n, val (n+1) ^ p = val n

namespace Tilt

variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]

public structure Data (p : ℕ) [Fact p.Prime] (A : Type*) [NormedCommRing A] [NormedAlgebra ℚ_[p] A] where
  ring : NormedCommRing (Tilt p A)
  ultra : letI := ring; IsUltrametricDist (Tilt p A)
  char : letI := ring; CharP (Tilt p A) p
  zero : letI := ring; ∀ n, (0 : Tilt p A).val n = 0
  one : letI := ring; ∀ n, (1 : Tilt p A).val n = 1
  mul : letI := ring; ∀ (x y : Tilt p A) n, (x*y).val n = x.val n * y.val n
  norm : letI := ring; ∀ x : Tilt p A, ‖x.val 0‖ = ‖x‖
  add : letI := ring
        ∀ (x y : Tilt p A) n, ‖(x+y).val n - (x.val n + y.val n)‖ ≤
          (p : ℝ)⁻¹ * max ‖x.val n‖ ‖y.val n‖
  lim : letI := ring
        ∀ (x y : Tilt p A) n, Tendsto
          (fun k => (x.val (n+k) + y.val (n+k)) ^ (p^k)) atTop (𝓝 ((x+y).val n))

public section

omit [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A] in
@[ext]
lemma ext {x y : Tilt p A} (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y; congr; exact funext h

omit [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A] in
lemma val_pow_p_pow (x : Tilt p A) (m n : ℕ) : x.val (n+m) ^ (p^m) = x.val n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, val_pow_p]; exact ih

end
end Tilt
end OAI.NumberTheory.Langlands
