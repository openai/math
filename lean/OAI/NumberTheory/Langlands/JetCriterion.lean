module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Infra
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.StableMap
public import OAI.NumberTheory.Langlands.ColorMark
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.FrameScreen
public import OAI.NumberTheory.Langlands.FundamentalCurve.MeanBound

/-!
# Internal criterion for detector infrastructure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open FundamentalCurve Shadow Forms Pairing

variable {k : Type} [Field k] {K : Kit k} {n : ℕ}

/-- Infrastructure prior to mixing and detection. -/
structure Scaffold {X : Axes K n} (C : X.Colors) : Prop where
  law : X.Law
  colors : C.Valid
  stable : X.F.screen.Stable
  kerSplit : X.W.KerSplit
  sylvester : X.s.Sylvester
  heats : X.F.Heats X.s
  separates : X.Separates
  face i : Nonempty (X.Face i)

/-- Unary anchor inputs. -/
structure _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Anchors [Points k] (m : Metering K) : Prop where
  valid : m.Valid
  stable : m.StableMap
  imprints : m.Imprints

class Criterion : Prop where
  infra {k : Type} [Field k] [Points k] [Points.HeightAPI k]
    {K : Kit k} {n} {m : Metering K} {X : Axes K n} {C : X.Colors} :
    m.Anchors → K.s.MeanBound → Scaffold C → C.Mixed m → X.Infra m ∧ X.Sharp m

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
