module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Picture
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.TokenCard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.PhaseConstruction
import OAI.NumberTheory.Langlands.FundamentalCurve.Landfall
import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Voyage
import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Knife
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Forecast
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow.Shadow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSplittingAPI.Splitting

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections
open Sites Standard

private theorem forecast : Recovery.Forecast :=
  by
    have := HaveShadow.proved
    have := Arith.BasedLifts.proved
    have := Arith.ResolutionAPI.proved_false
    have := TowerCompletionAPI.proved
    have := LevelCoverAPI.proved
    have := Transverse.BaseStrongAPI.proved
    have := ProductLawsAPI.proved
    have := ProductSplittingAPI.proved
    exact ⟨HaveShadow.proved, Recovery.HaveSplitting.proved,
      Recovery.HaveKnife.proved, Level.forecast_full⟩

variable {B : Base} [B.Valid] [B.R.NeutralTensor]
  (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CoreScores] [T.high.Table]

/-- Simple connectivity upstairs at left (the full unary stack). -/
theorem simple_top :
    SimpleSite (T.high.game.stage (Context.free _ 1)).stack := by
  exact T.simple_left forecast

variable [∀ L : T.Level, L.CompactLaws]
  [T.ApertureRules] [T.Sized] [T.Fabric]

theorem simple_plain (i : Standard.Shape) (h : i.ok .left) :
    SimpleSite (T.canvas.sheet.obj (Standard.Shape.index _ i)) := by
  exact T.simple_bare forecast i h

theorem card_universal (b : T.canvas.Baton) :
    b.phases.card.label.Universal := by
  exact T.universal_canvas forecast b

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
