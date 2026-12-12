module

public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Atlas
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Functional independence in one coordinate (analytic input)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open scoped ComplexConjugate
open MvPolynomial

def halfDisk : Set ℂ := Metric.ball (2⁻¹) (1/4)

abbrev Fiber (m : ℕ) := (Bool × Bool) ⊕ Fin m

def recordLogs (z : ℂ) (b c : Bool) :=
  let t := Complex.log (if b then 1 - z else z)
  if c then conj t else t

variable {L : ℕ}

def record (A : Atlas L) (m : ℕ) (z : ℂ) : Fiber m → ℂ
  | .inl (b,c) => recordLogs z b c
  | .inr k => A.fn k z

def Independence : Prop :=
  ∀ (L : ℕ) (A : Atlas L),
    (∀ k, k+2 ≤ L → ContinuousOn (A.fn k) halfDisk) ∧
    ∀ m : ℕ, m+1 ≤ L → ∀ p : MvPolynomial (Fiber m) ℂ,
      (∀ z ∈ halfDisk, aeval (record A m z) p = 0) →
      ∀ t : Fiber m → ℂ, aeval t p = 0

lemma half_center : (2⁻¹ : ℂ) ∈ halfDisk :=
  Metric.mem_ball_self (by norm_num)

lemma half_norm {z} (h : z ∈ halfDisk) : z ≠ 0 ∧ ‖z‖ < 1 := by
  have t : |‖z‖ - ‖(2⁻¹:ℂ)‖| < 1/4 := (abs_norm_sub_norm_le _ _).trans_lt
    (by rw [← dist_eq_norm]; exact h)
  norm_num [abs_lt] at t
  exact ⟨norm_pos_iff.mp (by linarith), by linarith⟩

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
