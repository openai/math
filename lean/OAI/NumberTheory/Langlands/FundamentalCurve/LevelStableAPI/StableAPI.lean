module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AtLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# Stable intermediate subsystem descent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections


class LevelStableAPI : Prop where
  descend {B : Base} [B.Valid] [B.R.NeutralTensor]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    (H K : Subgroup T.K) (U : T.D.sub.sys.Sub)
    (hh : IsClosed (H : Set T.K)) (hu : U.AttainClosed)
    (stable : ∀ g ∈ H, ∀ {X} {x : T.D.sub.sys.pred X},
      U.mem x → U.mem (T.D.action.act (1, g) x))
    (le : T.atLevel H ≤ U)
    (hk : ∀ g ∈ H, (∀ {X} {x : T.D.sub.sys.pred X},
      U.mem x → T.D.action.act (1, g) x = x) → g ∈ K) :
    T.atLevel K ≤ U

end OAI.NumberTheory.Langlands.FundamentalCurve
