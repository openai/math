module

public import OAI.NumberTheory.Langlands.KeepsOpt

/-!
# Greatest optimizer retained
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith
open scoped Ac

theorem greatest {R : Arith} [R.Coherent] (A : R.Bundle)
    {s : Set A.Cut} (h : A.KeepsOpt s)
    (J : CutTilt A.Cut) (hJ : J.Uses (· ∈ s)) (x : ℝ) :
    ∃ u ∈ s, A.payoff J x u = A.tiltSup J x ∧
      ∀ p, A.payoff J x p = A.payoff J x u → p ≤ u := by
  let D := A.degree + J.charges
  let v := J.weightSum - x
  have hd : A.d ⊥ ≠ ⊥ := A.degree.bot.trans_ne EReal.zero_ne_bot
  have g := D.topOpt_mem (a := ⊥) (b := ⊤) bot_le v
  refine ⟨_, (h.charged_mem h.bot h.top bot_le hd J hJ v).1, ?_⟩
  have eq : A.payoff J x = D.reward v :=
    (congrArg (A.payoff J) (sub_sub_cancel J.weightSum x).symm).trans
      (A.payoff_charges ..)
  change _ = iSup (A.payoff J x) ∧ _
  rw [eq,g.2]
  refine ⟨le_antisymm ?_ (iSup_le (fun _ => D.reward_le_optVal ⟨bot_le,le_top⟩ _)),
    fun p hp => D.le_topOpt ⟨⟨bot_le,le_top⟩,hp⟩⟩
  exact le_iSup_of_le _ g.2.ge

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
