module

public import OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw.Parameter
public import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GenuineSpine
import OAI.NumberTheory.Langlands.EulerBridge
import OAI.NumberTheory.Langlands.WD.WDEuler

/-!
# Completed analytic input for prime law

As in P8 Pure.Spectral, applied here for FE and order.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw

open ArithmeticIntersections FundamentalCurve HeckeLFunctions GlobalLanglandsGroup

theorem localInput : LocalInput := by
  intro _ _ _ _ _ _ _ h
  exact h.eulerRoots

theorem analyticInput [EnoughSpectra] [GenuineSpine] {B : Base} [B.Valid]
    (T : Tower B) [T.Valid] : AnalyticInput T.K := by
  intro _ _ _ _ P hu
  obtain ⟨X,rfl⟩ : ∃ X : URep.Class _, X.toParam = P := ⟨_, P.toParam_ucl hu⟩
  obtain ⟨m,hm⟩ := HasSpectra.spectrum X
  have h := EnoughSpectra.analytic (EulerBounds.tempered X) hm
  rw [← Param.fullEuler_eq_locFamily]
  exact ⟨h.fe,h.order⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw
