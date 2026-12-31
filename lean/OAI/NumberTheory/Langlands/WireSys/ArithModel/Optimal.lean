module

public import OAI.NumberTheory.Langlands.Optimized
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.CutTilt
public import OAI.NumberTheory.Langlands.Degree.OptInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree

/-!
# Optimal predicate for a finite tilt

Internal optimization on any complete wire system modeled in coherent arithmetic.
No optimizer compatibility with ambient assumed. As usual by upper semicontinuity
and supermodularity we can take a greatest optimizer. Hence it persists under
symmetries (or embeddings) fixing the problem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open ArithmeticIntersections.Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
    (M : S.ArithModel) [M.R.Coherent] {X : C}

/-- Degree functional on predicates. -/
def degree (X : C) : Degree (S.pred X) where
  toFun p := M.d p
  bot := by
    change (M.bundle X).degree (M.emb ⊥) = 0
    rw [M.emb.app_bot]
    exact Degree.bot _
  top_ne_bot := by
    change (M.bundle X).degree (M.emb ⊤) ≠ ⊥
    rw [M.emb.app_top]
    exact Degree.top_ne_bot _
  bounded :=
    let ⟨c, hc⟩ := (M.bundle X).degree.bounded
    ⟨c, fun _ => hc _⟩
  supermod p q := by
    change _ ≤ (M.bundle X).d (M.emb (p ⊔ q)) + (M.bundle X).d (M.emb (p ⊓ q))
    rw [M.emb.app_sup, M.emb.app_inf]
    exact (M.bundle X).degree.supermod (M.cut p) (M.cut q)
  usc :=
    (M.bundle X).degree.upperSemicontinuous.comp
      (isometry_iff_dist_eq.mpr M.dist_cut).continuous

variable [S.Complete]

variable (J : CutTilt (S.pred X)) (x : ℝ)

theorem payoff_eq (p : S.pred X) :
    (M.bundle X).payoff (M.tilt J) x (M.cut p) =
      (M.degree X + J.degree).reward (-x) p := by
  simp only [Bundle.payoff, tilt, List.map_map, Function.comp_def, ← cut_inf, rk_cut,
    Degree.reward, Degree.add_apply, CutTilt.degree_apply, CutTilt.bonus, inf_comm p,
    neg_mul, EReal.coe_neg, sub_eq_add_neg]
  rfl

/-- Greatest optimizer. -/
def optimal : S.pred X :=
  (M.degree X + J.degree).topOpt ⊥ ⊤ (-x)

private theorem optimal_mem :
    M.optimal J x ∈ (M.degree X + J.degree).opts ⊥ ⊤ (-x) := Degree.topOpt_mem _ bot_le _

theorem payoff_le_optimal (p : S.pred X) :
    (M.bundle X).payoff (M.tilt J) x (M.cut p) ≤
      (M.bundle X).payoff (M.tilt J) x (M.cut (M.optimal J x)) := by
  rw [payoff_eq, payoff_eq, (optimal_mem ..).2]
  exact Degree.reward_le_optVal _ ⟨bot_le, le_top⟩ _

theorem tiltSup_optimal :
    M.tiltSup J x = (M.bundle X).payoff (M.tilt J) x (M.cut (M.optimal J x)) := by
  rw [tiltSup_eq]
  exact le_antisymm (iSup_le (M.payoff_le_optimal J x)) (le_iSup_of_le (M.optimal J x) le_rfl)

theorem d_optimal_ne_bot : M.d (M.optimal J x) ≠ ⊥ := by
  have h := (M.degree X + J.degree).optVal_ne_bot (a := ⊥) (b := ⊤)
    (x := ⊤) ⟨le_top, le_rfl⟩ (Degree.top_ne_bot _) (-x)

  rw [← (optimal_mem ..).2, ne_eq, Degree.reward_eq_bot, Degree.add_apply] at h
  intro hb
  change (M.degree X) (M.optimal J x) = ⊥ at hb
  exact h (by rw [hb, EReal.bot_add])

theorem optimal_fix (e : S.Emb S) (hd : ∀ p : S.pred X, M.d (e p) = M.d p)
    (hJ : J.Uses (fun p => e p = p)) :
    e (M.optimal J x) = M.optimal J x := by
  have hb (p : S.pred X) : J.bonus (e p) = J.bonus p := by
    refine congrArg List.sum (List.map_congr_left ?_)
    intro q hq
    conv => lhs; rw [← hJ q hq]
    rw [← e.app_inf, e.rk_app]
  apply eq_of_le_of_rk_ge _ (e.rk_app _).ge
  refine Degree.le_topOpt _ ⟨⟨bot_le, le_top⟩, ?_⟩
  rw [← (M.optimal_mem J x).2]
  have he : ∀ p, M.degree X (e p) = M.degree X p := hd
  simp only [Degree.reward, Degree.add_apply, CutTilt.degree_apply, he, hb, e.rk_app]

end OAI.NumberTheory.Langlands.WireSys.ArithModel
