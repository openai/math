module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.GrandRiemannHypothesis
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Harmonic
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard

/-! Specialization to the harmonic height representation itself. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

open scoped ED.Standard
attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughLocal

theorem grandHeight {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    Grand T.heightRep ι ∧ FlowModes T.harmonic ι := by
  exact ⟨grand T ι T.harmonic, flowModes T ι T.harmonic⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
