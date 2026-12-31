module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Anchor
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Horizon
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Separates
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Heat

/-!
# Infrastructure for powers

Top-level detector API consumed on the necessity side of the lifting theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open FundamentalCurve Forms Pairing

variable {k : Type} [Field k] [Points k] {K : Kit k}

/-- One axes has all the ingredients. -/
structure Infra {n : ℕ} (X : Axes K n) (m : Metering K) : Prop where
  law : X.Law
  horizon : X.Horizon
  detection : X.Detection m
  kerSplit : X.W.KerSplit
  splittable : X.F.Splittable X.s
  heats : X.F.Heats X.s
  separates : X.Separates

/-- Detector infrastructure available. -/
def Has (m : Metering K) (n : ℕ) : Prop :=
  ∃ X : Axes K n, X.Infra m

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
