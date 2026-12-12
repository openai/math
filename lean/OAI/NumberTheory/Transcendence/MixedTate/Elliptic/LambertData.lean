module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# Lambert sums for uniformization: interface

We use the recurrence and analyticity, which determine all finite jets.
For instance R(q,u) represents

  ∑ qⁿ / (1−uqⁿ)²,   n≥0.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Domain of use. -/
def LambertDomain (q u : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ∀ n : ℕ, u * q^n ≠ 1

structure LambertData where
  R : ℂ → ℂ → ℂ
  S : ℂ → ℂ → ℂ
  analytic_R {q u} : LambertDomain q u → AnalyticAt ℂ (Function.uncurry R) (q,u)
  analytic_S {q u} : LambertDomain q u → AnalyticAt ℂ (Function.uncurry S) (q,u)
  recur_R {q u} : LambertDomain q u → R q u = 1 / (1-u)^2 + q * R q (u*q)
  recur_S {q u} : LambertDomain q u → S q u = (1+u) / (1-u)^3 + q * S q (u*q)

def LambertData.X (L : LambertData) (q u v : ℂ) : ℂ :=
  1/12 + u * L.R q u + v * L.R q v - 2 * q * L.R q q

def LambertData.Y (L : LambertData) (q u v : ℂ) : ℂ :=
  u * L.S q u - v * L.S q v

variable {q u : ℂ}

lemma LambertDomain.next (h : LambertDomain q u) : LambertDomain q (u*q) := by
  refine ⟨h.1, fun n => ?_⟩
  rw [mul_assoc, ← pow_succ']
  exact h.2 _

lemma lambertDomain_ball (hq : ‖q‖ < 1) (hu : ‖u‖ < 1) : LambertDomain q u := by
  refine ⟨hq, fun n e => ?_⟩
  have : ‖u * q^n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hu
  simp [e] at this

lemma lambertDomain_unit (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) (hu' : u ≠ 1) :
    LambertDomain q u := by
  refine ⟨hq, ?_⟩
  rintro (_ | n)
  · simpa
  rw [pow_succ', ← mul_assoc]
  exact (lambertDomain_ball hq (by rw [norm_mul]
                                   exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt hq)).2 n

lemma lambertDomain_zero (hu : u ≠ 1) : LambertDomain 0 u := by
  refine ⟨by simp, ?_⟩
  rintro (_ | n) <;> simp [hu]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
