module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.StageFactory.Factory
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Deck
import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.VarClosure

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

theorem StageFactory.proved : StageFactory := by
  have := Slide.sliding.{0,0,0}
  have := Slide.chargedSliding.{0,0,0}
  exact StageFactory.ofSliding

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
