module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Inlet

/-!
# Finite archimedean chaining hypothesis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Breaker

/-- Diameter target at level `j`. -/
def span (s : Shoal) (j : ℕ) := 16000 / s.m / (2^j : ℝ)^16

def strike (b : ℝ) (j : ℕ) := 1 / b^6 / 2^j

def cost (b : ℝ) (j : ℕ) := Real.exp (-(b^4 * 2^j))

open ArithmeticIntersections Arith BS

variable {R : Arith} [Coherent R]
variable {X : Reg R} {J : Type} {d : ℕ}

structure Budget (s : Shoal) (b : ℝ) (d : ℕ) : Prop where
  big : (2:ℝ)^2048 ≤ b
  few : (d:ℝ) ≤ b
  tall : 0 < s.m
  grant : 1/b^4 ≤ s.η

def Spaced (pos : J → Fin d → ℂ) (k : ℕ) :=
  ∀ x y, (∀ a, 2^k * dist (pos x a) (pos y a) < 1) → x = y

def Edges (s : Shoal) (b : ℝ) (k : ℕ)
    (pos : J → Fin d → ℂ) (f : J → BS X) :=
  ∀ j, j ≤ k → ∀ x y, (∀ a, dist (pos x a) (pos y a) ≤ span s j) →
    (f x).call (f y) (strike b j) ≤ cost b j

end Breaker

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
