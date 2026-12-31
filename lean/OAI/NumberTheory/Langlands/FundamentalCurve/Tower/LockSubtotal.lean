module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
public import OAI.NumberTheory.Langlands.MotionPolicy

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

noncomputable def levelLock {B : Base} (T : Tower B) [Evaluators T.K] [LevelPolicy T.K]
    (S : Finset Nat.Primes) : T.Lock where
  H := policyLevel T.K S
  normal := inferInstance
  closed := policyLevel_closed

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
