module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Engine
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Recovery
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Post

/-! Closing the engine. For visibility alone see also `Delivery.winVisibility` (same namespace). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

theorem smallWin : SmallWin := smallWin_of issuance

theorem returnEngine : ReturnEngine := returnEngine_of issuance


end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
