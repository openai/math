module

public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankPP

universe u

variable {C : Ac.{u}} (S : RankPP C) {X : C}

instance : Ranked (S.pred X) where
  rk p := S.len p
  rk_strictMono := @S.strict X
  rk_sup_add_rk_inf := by exact S.len.sup_add_inf

theorem rk_eq (p : S.pred X) : rk p = S.len p := rfl

@[simp] theorem rk_bot : rk (⊥ : S.pred X) = 0 := S.len.bot

theorem rk_nonneg (p : S.pred X) : 0 ≤ rk p :=
  (rk_bot S).symm.le.trans (rk_mono bot_le)

instance : MetricSpace (S.pred X) := Ranked.metricSpace _

example : RankMetric (S.pred X) := inferInstance

theorem gap_eq (p q : S.pred X) : gap p q = S.len.gap p q := rfl

theorem dist_eq (p q : S.pred X) : dist p q = S.len.dist p q := rdist_eq p q

/-- Completeness of all predicates in the rank metric. -/
class Complete : Prop where
  completeSpace (X : C) : CompleteSpace (S.pred X)

attribute [instance] Complete.completeSpace

end OAI.NumberTheory.Langlands.RankPP
