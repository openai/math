module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.OpticAPI

/-!
# Observation in the ambient realization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open Cohom

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {U : T.Screen y} {s : Seat U.F}
    (b : U.Booth s)
    (A : T.Atlas) [A.Valid]

abbrev label := (b.e.atlas A).label

def focus := (b.label A).source.focusing 1 1

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveTapeAPI]

theorem good : (b.label A).source.Good b.e.tower.sample 1 := by
  have := b.e.tower_valid
  have := b.e.atlas_valid A
  exact (b.e.atlas A).isTape.source_good

theorem neBot : (b.focus A).NeBot :=
  KernelSource.CanFocus.neBot (b.good A).canFocus zero_lt_one 1

theorem optic [OpticAPI] : (b.label A).Optic (b.focus A) := by
  have := b.e.tower_valid
  have := b.e.atlas_valid A
  have := b.neBot A
  exact (b.e.atlas A).isTape.optic le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
