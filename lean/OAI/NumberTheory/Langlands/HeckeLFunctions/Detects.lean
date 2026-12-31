module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi.SquareLift
public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeightBasic

/-!
# The weight detection bound

Paper 3 §§13–14 (`det:extraction` physical input, `det:radical` implication).
Given a physical price and a map of definite representatives at it,
we will show an upper bound on the weight coordinates of a symmetric
tensor t. For any given ordinary lift D of a rational tensor x,
the bound is cost(|D|) plus projective cost of x−t.

We record here just the needed variant of the manuscript inequalities:
supremum of weight norms as lower bound (weaker constant for mixed term
than the full nuclear inequality). No separate seminorm γ is necessary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Analysis.Langlands

open FundamentalCurve Forms

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {n : ℕ}

attribute [local instance] InnerProductSpace.complexToReal

/-- The physical extraction inequality, all legs simultaneously. -/
def Detects (Q : QuatStr H) (a : Trop.Price k R) (j : Legs n H →L[ℝ] a.q.H) : Prop :=
  ∀ {x : Square ℚ (Phi R)} {D : Trop k R}, Phi.SquareLift x D → ∀ t : Tens n H,
    ‖wtT Q t‖ ≤ a |D| + ‖PSquare.map j t - Square.mapP_rat ℝ a.q.of.toAddMonoidHom x‖

end OAI.NumberTheory.Langlands.HeckeLFunctions
