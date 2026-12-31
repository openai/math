module

public import OAI.NumberTheory.Langlands.JetCriterion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Game
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-!
# Detectors at levels

Single-leg statement for Paper 2, many-leg statement for Paper 3.
These are infrastructure statements: templates to fill at intended
levels, enabling necessity for powers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Detection

open FundamentalCurve Shadow Forms Pairing

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level)

/-- Kit on given cohomology space. -/
abbrev kit (H : Harmonic L.ground.K) : Kit B.k where
  G := L.ground
  g := L.game
  arena := L.arena
  s := L.score
  H := H

/-- Single-leg statement. -/
class Single : Prop where
  one {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] [Points B.k] [Points.HeightAPI B.k]
    (L : T.Level) : ∀ {H} (m : Metering (kit L H)), m.Anchors → Axes.Has m 1

/-- Many-leg statement; specific Harmonic required here (quat structure matters). -/
def Many [Points B.k] {H} (m : Metering (kit L H)) : Prop :=
  ∀ {n}, 0 < n → Axes.Has m n

end OAI.NumberTheory.Langlands.HeckeLFunctions.Detection
