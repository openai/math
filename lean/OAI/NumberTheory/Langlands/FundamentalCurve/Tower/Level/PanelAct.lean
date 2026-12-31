module

public import OAI.NumberTheory.Langlands.WireSys.Sub.Panel.PanelAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Intervals

/-!
# The action on cuts above scalar intervals
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith WireSys WireSys.Sub
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

namespace Level

variable (L : T.Level)

/-- An inclusion of scalar into the horizontal category for L, as a panel. -/
abbrev ScalarPanel (c d : Bool) := Panel B.D.sub L.D.sub c d

variable {c d e : Bool}

/-- The action on cuts on scalar intervals, characterized by the given action
on wires. -/
def ActsOnPanel (P : L.ScalarPanel c d) (a : P.sys.RightAct L.K) : Prop :=
  ∀ k, P.Lifts P (L.D.fiber.action.act k) (a.act k)

variable [B.Valid] [T.Valid] [TowerAPI]

theorem panel_nonempty [WireIntervalAPI] (h : c ≤ d) : Nonempty (L.ScalarPanel c d) :=
  (WireIntervalAPI.inclusion B L.quotient_scalar.sub_le h).elim fun m hm =>
    ⟨m, WireIntervalAPI.valid B _ _, WireIntervalAPI.valid B _ _, hm⟩

theorem panel_continuous (P : L.ScalarPanel c d) (a : P.sys.RightAct L.K)
    (ha : L.ActsOnPanel P a) :
    a.IsContinuous :=
  P.continuous_action (a := L.D.fiber.action)
    (L.continuous.comp _ (continuous_const.prodMk continuous_id)) ha

variable [BasedLiftAPI d] [BasedUniqueAPI]

theorem exists_panel_action (P : L.ScalarPanel c d) :
    ∃ a : P.sys.RightAct L.K, L.ActsOnPanel P a := by
  apply P.exists_action L.D.fiber.action
  · intro k
    ext X p
    apply L.D.fiber.sub.incl.injective
    rw [Emb.comp_app, ← SubRightAct.eval_incl]
    change L.D.eval (1,k) (B.D.sub.incl p) = B.D.sub.incl p
    have h : (TimeGroup.scalar (G := L.K)).toMonoidHom (1,k) = 1 :=
      Prod.ext rfl (Subsingleton.elim ..)
    rw [L.quotient_scalar.eval _ (B.D.sub.incl_mem p), h, SubRightAct.eval_incl]
    rw [RightAct.act_one]; rfl
  · intro k X p
    have h := L.scales (1,k) (L.D.sub.incl_mem p)
    rw [SubRightAct.eval_incl] at h
    apply h.trans
    simp [TimeGroup.scale]
    rfl

/-- Panels over the same scalar category compare equivariantly at higher
levels. -/
theorem panel_compare {L M : T.Level} (h : L ≤ M) (P : L.ScalarPanel c d) (Q : M.ScalarPanel c e)
    (a : P.sys.RightAct L.K) (ha : L.ActsOnPanel P a)
    (b : Q.sys.RightAct M.K) (hb : M.ActsOnPanel Q b) (hc : d ≤ e) :
    ∃ f : P.sys.Emb Q.sys, P.Lifts Q (inclusion (sub_le h)) f ∧ f.comp P.emb = Q.emb ∧
      ∀ k, (b.act k).comp f = f.comp (a.act (projOfLE h k)) := by
  let j := inclusion (sub_le h)
  obtain ⟨f, hf, he⟩ := P.exists_lift Q j (Emb.ext fun _ => rfl) (fun _ _ => rfl) hc
  refine ⟨f,hf,he,fun k => P.emb_ext fun X p => ?_⟩
  rw [Emb.comp_app, Emb.comp_app, hf p, ha _ p, hb k _, hf _]
  apply congrArg Q.spot.app
  apply M.D.fiber.sub.incl.injective
  rw [← SubRightAct.eval_incl]
  change M.D.eval (1,k) (L.D.sub.incl p) = L.D.sub.incl (L.D.action.act _ p)
  rw [(quotient_of_le h).eval _ (L.D.sub.incl_mem p), SubRightAct.eval_incl]
  rfl

end Level
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
