module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Recorded
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelMetering

/-!
# Head goal: sounding realizations
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level}
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

open Forms
variable [SecondCountableTopology T.K]
variable [B.Valid] [T.Valid] [HaveHeightSpectrum]
variable [Points B.k] [Points.FramesAPI B.k] [L.CoreScores]

abbrev house (L : T.Level) := L.kit L.harmonic

abbrev room (L : T.Level) (n : ℕ) := (house L).ord n

/-- A term is a tune near t if it has a realization as a near signed
list (actual marks in proximity to t), and one can take a single
word including any further two elements. -/
def Tune (t : Tens n L.height) (d₀ : Dial) (ε : ℝ) (D : Trop B.k (Screen L n)) : Prop :=
  ∀ x y : Screen L n,
  ∃ (d : Type) (_ : Fintype d) (f : Script (d → ℚ))
    (w : B.pool.Word) (X : L.Spool) (a : Instrument n d X) (R : Roll a w)
    (A : Annex L) (α : Accent A n d) (z : a.C) (r : Framed.Route d a.C),
    Tuned A a α z ∧ d₀.rel a.frame z r ∧ R.sound f r = D ∧
    dist (f.tensor α) (A.embedT t) < ε ∧
    x ∈ sheet L n w ∧ y ∈ sheet L n w

/-- Tunes lift raw tensors which approximate in marking norm, too. -/
def Crafted (L : T.Level) [L.CoreScores] : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (t : Tens n L.height) (d₀ : Dial) (ε : ℝ), 0 < ε →
    ∃ D x, Tune t d₀ ε D ∧ Phi.LiftOf ((house L).total (room L n)) x D ∧
      Close L.metering t ε x

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
