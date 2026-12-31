module
import OAI.NumberTheory.Langlands.Profile.Translate
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryPage

/-! Jet pages follow right translation of requests. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

lemma kernel_action (w : NNReal) (f) (z) :
    L.D.action.act z (hl.kernel w f) = hl.kernel w (f.right z) := by
  apply L.D.sub.incl.injective
  rw [← L.D.eval_incl, hl.onWires.incl_kernel, hl.onWires.incl_kernel]
  exact hl.eval_kernel w.property f z

lemma jet_action {f : Profile L.K} (hf : f.mass ≤ w) (z) (x : L.unary.pred X) :
    L.D.action.act z (hl.jet w f x) = hl.jet w (f.right z) x := by
  apply L.D.sub.incl.injective
  rw [← L.D.eval_incl, L.eval_eq_act, hl.onWires.incl_jet hf,
    hl.onWires.incl_jet ((f.mass_right z).le.trans hf)]
  exact hl.generic.act (wire_core x) hf z

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
