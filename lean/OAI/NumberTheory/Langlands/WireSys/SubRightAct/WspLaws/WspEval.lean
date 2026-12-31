module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Wsp
public import OAI.NumberTheory.Langlands.GapEvalAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.TanStab

/-!
# Wire specialization compares with tangents
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct.WspLaws

open ArithmeticIntersections Arith FundamentalCurve

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct G} (h : D.WspLaws)
variable {v : R.Place} (s : Specialization v) [s.Good] [EvalGapKit]

include h

theorem wspGap_eval (e : v.Eval) {X} {p q : R.wires.pred X}
    (hp : D.sub.mem p) (hq : D.sub.mem q) :
    D.wspGap (D.restrictSpec e.point) p q = e.tanGap s (R.ofN X) p q :=
  (h.restrict_gap e.point hp hq).trans (e.point_spGap s (h.visible hp) (h.visible hq))

variable {e : v.Eval} {x : D.Pt} (hx : D.restrictSpec e.point = x.toPoint)

include hx

theorem wsp_tanGap {X} {p q : R.wires.pred X} (hp : D.sub.mem p) (hq : D.sub.mem q) :
    gap (D.wsp x p) (D.wsp x q) = e.tanGap s (R.ofN X) p q := by
  rw [h.wsp_gap x hp hq, ← hx, h.wspGap_eval s e hp hq]

theorem wsp_tanDist {X} {p q : R.wires.pred X} (hp : D.sub.mem p) (hq : D.sub.mem q) :
    dist (D.wsp x p) (D.wsp x q) = e.tanDist s (R.ofN X) p q :=
  congrArg₂ _ (h.wsp_tanGap s hx hp hq) (h.wsp_tanGap s hx hq hp)

theorem tanStab_iff (z : G) :
    D.TanStab s e z ↔ z • x = x := by
  constructor
  · intro hz
    refine h.wsp_ext fun X p hp => ?_
    rw [h.wsp_smul x z hp]
    exact (dist_eq_zero.mp ((h.wsp_tanDist s hx hp (D.eval_mem z p)).trans (hz X p hp))).symm
  · intro hz X p hp
    rw [← h.wsp_tanDist s hx hp (D.eval_mem z p), ← h.wsp_smul x z hp, hz, dist_self]

end OAI.NumberTheory.Langlands.WireSys.SubRightAct.WspLaws
