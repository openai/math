module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! A grammar for generated chart expressions (Main lines 3262ff).

We work in an ambient field, on a tuple of elements algebraically independent over
the rationals. Regard the tuple as generic affine coordinates. Instead of formal syntax
for composites of maps on the affine space, we can track the allowed transformations
of tuples within the field itself.

The quantity tracked by `Generated` stands for the logarithmic Jacobian. We generate it by
recipes implementing the chain rule. There is no need in the switches argument itself
to identify it as a Jacobian of some actual map: we can just prove the desired estimate
on the generated expressions, then show that actual Jacobians of interest admit
valuation-wise domination by these. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial Function

def extend {I K : Type} (x : I → K) (t : K) : Option I → K :=
  fun z => z.elim t x

variable {I K : Type} [Field K] [CharZero K] [DecidableEq I]

/-- Polynomial functions in the other variables. -/
def others (x : I → K) (i : I) : Subalgebra ℚ K :=
  Algebra.adjoin ℚ (x '' {k | k ≠ i})

/-- Transformation of a tuple tracking output tuple, ordinary determinant
factor and complexity level. At level one we restrict homotheties to reflections,
coordinate changes to one or two variables. -/
inductive Move (x : I → K) : (I → K) → K → ℕ → Prop
 | reflect (i : I) (a : ℚ) : Move x (update x i ((2 : K) * a - x i)) (-1) 1
 | invert (i : I) : Move x (update x i (x i)⁻¹) (-1 / x i ^ 2) 1
 | pair (i j : I) (h : i ≠ j) :
    Move x (update (update x i (x i)⁻¹) j (x j / x i)) (-1 / x i ^ 3) 1
 | monic (i : I) (p : K[X]) (hm : p.Monic) (hd : 2 ≤ p.natDegree)
      (hc : ∀ n, p.coeff n ∈ others x i) :
    Move x (update x i (p.eval (x i))) ((derivative p).eval (x i)) p.natDegree

variable [Fintype I]

/-- Our separated expressions use just translations. -/
def Separated (x : I → K) (j : K) : Prop :=
  ∃ c : I → ℚ, j = ∏ i, (x i - c i)⁻¹

/-- A generated expression of specified costs. Each occurrence of a transformation
contributes its level to the multiset. -/
inductive Generated : (I → K) → K → Multiset ℕ → Prop
 | sep {x : I → K} {j : K} (h : Separated x j) : Generated x j 0
 | step {x y : I → K} {d j : K} {n : ℕ} {l : Multiset ℕ}
     (move : Move x y d n) (tail : Generated y j l) : Generated x (d * j) (n ::ₘ l)

end OAI.NumberTheory.Vojta.Unbounded.Switch
