module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detects
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Pauli

/-!
# Traceless two-leg estimate for physical anchors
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

/-- Spectral diameter test on a pair of legs in the weight. -/
def Weight.spin (w : Weight n H) (p : PairIdx n) : ℝ :=
  spread2 (w.1 p.i) (w.1 p.j) ‖w.2 p‖

/-- Sharp pair bound (traceless part only). -/
def DetectsPair (Q : QuatStr H) (a : Trop.Price k R) (j : Legs n H →L[ℝ] a.q.H) : Prop :=
  ∀ {x : Square ℚ (Phi R)} {D : Trop k R}, Phi.SquareLift x D → ∀ (t : Tens n H) (p : PairIdx n),
    (wtT Q t).spin p ≤ a |D| + ‖PSquare.map j t - Square.mapP_rat ℝ a.q.of.toAddMonoidHom x‖

end OAI.NumberTheory.Langlands.HeckeLFunctions
