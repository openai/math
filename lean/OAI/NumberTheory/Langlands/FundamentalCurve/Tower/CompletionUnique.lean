module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System

/-!
# Uniqueness of the action on the completion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {a b : B.R.wires.SubRightAct T.Z}
  {X : B.R.N} {p q : B.R.wires.pred X}

private lemma dist_eval (hp : a.sub.mem p) (hq : a.sub.mem q) (z : T.Z) :
    dist (a.eval z p) (a.eval z q) = dist p q := by
  erw [a.eval_of_mem _ hp, a.eval_of_mem _ hq, Emb.dist_app, Emb.dist_app]
  rfl

theorem CompletedBy.unique (ha : T.CompletedBy a) (hb : T.CompletedBy b) : a = b := by
  refine SubRightAct.ext ?_ ?_
  · ext X p
    rw [ha.mem_iff, hb.mem_iff]
  · intro z X p hp
    rw [ha.mem_iff] at hp
    apply dist_le_zero.mp
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    obtain ⟨x, ⟨q,hx⟩,hd⟩ := Metric.mem_closure_iff.mp hp (ε/2) (half_pos hε)
    have e := ((ha.extends_level q).2 z hx).symm.trans ((hb.extends_level q).2 z hx)
    refine (dist_triangle _ (a.eval z x) _).trans ?_
    rw [dist_eval ((ha.mem_iff _).mpr hp) ((ha.extends_level q).1 hx), e,
      dist_comm (b.eval z x),
      dist_eval ((hb.mem_iff _).mpr hp) ((hb.extends_level q).1 hx)]
    exact (add_le_add hd.le hd.le).trans_eq (add_halves _)

theorem CompletedBy.eq (ha : T.CompletedBy a) : a = T.D :=
  ha.unique (T.completedBy_of_exists ⟨_, ha⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
