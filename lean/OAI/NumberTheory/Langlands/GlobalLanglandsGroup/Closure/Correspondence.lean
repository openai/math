module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Genuine
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalCorrespondence
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Forward
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Ramanujan
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.MackeyProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge

/-! Global correspondence including the local statements. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam
attribute [local instance] genuine
attribute [local instance] weak twist pu corr

variable {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]

theorem llcAndMatch : LocalReciprocityGL ∧ RecMatch T.K := by
  have := locPicard T.K
  have := locSM1 T.K
  have := locMackey T.K
  have := Closure.weakRec T
  exact llc T.K ramanujan

theorem recMatch : RecMatch T.K := by
  exact (llcAndMatch T).2

/-- P6 loc:main, finite LLC. -/
theorem finiteLLC : LocalReciprocityGL := by
  obtain ⟨_, _, T, _⟩ := existsTower
  exact (llcAndMatch T).1

/-- P6 intro:main, and loc:main (local group identifications and
compatibility with LLC). -/
theorem main {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    (n : ℕ) [NeZero n] : GlobalCorrespondence T.K ι n := by
  have := recMatch T
  exact globalCorrespondence T.K ι n

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
