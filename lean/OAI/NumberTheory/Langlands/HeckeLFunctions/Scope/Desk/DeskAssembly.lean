module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.HaveConsole
public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveHeat.HeatAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireConsole
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Sound.WirePencils
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Sound.InducedGood
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Good.FramePlay
import OAI.NumberTheory.Langlands.FundamentalCurve.Pool
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Shift.ShiftMore
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Beam.Valid.BeamLaws

/-!
# Fitting desks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk

open FundamentalCurve Shadow ArithmeticIntersections
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {k : Type} [Field k] [Uncountable k]
  (D : S.Desk k) {b : S.Beam}

theorem fits [HaveConsole] [HaveDiffuse] [S.sys.Attained] (h : b.Valid) : D.Fits b := by
  have law : (D.W b).Laws := h.laws D.scalar
  have so : (D.F b).Sound := (D.W b).consoleFrame_sound D.pool
  have good : (D.F b).Good (D.s b) := so.good_induced
  let play : (D.s b).Play D.m := good.play
  let pen : D.m.Pencils := by
    apply so.pencils (Shift.id S).eval
    intro X x
    exact ((Shift.id S).rank (X := X) (Y := X) x).symm
  exact ⟨h, law, (D.W b).consoleFrame_stable D.pool, good, pen, play,
    (D.s b).regular_meter⟩

theorem Fits.warm [HavePricing] [HaveHeat] {R : Arith} [R.Coherent]
    {D : S.Desk k} (d : D.Fits b) {e : (D.W b).Engine R} (he : e.Valid) :
    D.Warm b := by
  let := d.laws
  let : Scores.Play (W := (D.W b).Live) D.m (D.s b) := d.play
  let : Model.Pencils (W := (D.W b).Live) D.m := d.pencils
  have p := d.good.pricedEngine he
  exact ⟨p.carries, HaveHeat.heats d.good he p⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk
