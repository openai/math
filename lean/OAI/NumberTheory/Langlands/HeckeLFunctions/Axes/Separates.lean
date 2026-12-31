module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Face
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Apart

/-!
# Separated rows interface

If two units and their inverses come from backgrounds on disjoint words,
their asymptotic physical charges are additive, hereditarily under splitting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open FundamentalCurve Pairing

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} (X : Axes K n)

/-- Reading the background on one word. -/
def Reads (I : Finset X.P.I) (a : X.d.R) : Prop :=
  ∃ x : BG K n, x.val ∈ (K.g.stage _).bg I ∧ X.read x = a

/-- Separation law. -/
def Separates : Prop :=
  ∀ {I J} {x y : X.d.Rˣ}, Disjoint I J →
    X.Reads I x → X.Reads I (x⁻¹ : X.d.Rˣ) →
    X.Reads J y → X.Reads J (y⁻¹ : X.d.Rˣ) →
    X.F.Apart X.s x y

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
