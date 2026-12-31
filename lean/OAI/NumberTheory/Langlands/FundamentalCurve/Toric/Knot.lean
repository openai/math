module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Surf

/-!
# Interpolation data for power picker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Knot

open Polynomial Surf

abbrev WireZ := ℤ[X]

variable {n : ℕ}

def node (a : Fin n) : WireZ := X^(a.val+1)

def lag (n : ℕ) : WireZ := X^n * (X^n.factorial-1)

abbrev Lace (n k : ℕ) := Fin n → Fin k → ℕ → WireZ

def part {k} (p : Lace n k) (a : Fin n) (i j : ℕ) : WireZ :=
  ∑ u, p a u j * θ (node a) i u.val

structure Good {k : ℕ} (d : ℕ) (p : Lace n k) : Prop where
  glue : ∀ {i}, i < n*k → ∀ j,
    ∑ a, part p a i j = if i=j then lag n ^ (n*k) else 0
  tame : ∀ {i}, i < n*k → ∀ a j,
    (part p a i j).natDegree ≤ d*(n*k) ∧
    ∀ b, ((part p a i j).coeff b).natAbs ≤ 2^(d*(n*k))

structure Kit (n : ℕ) where
  d : ℕ
  ge : n ≤ d
  p (k) : Lace n k
  ok (k) : Good d (p k)

def Knots := ∀ n, Nonempty (Kit n)

end Knot

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
