module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Layer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.TwinDegree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.TwinSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-!
# Cut degrees in loss layers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

private theorem rank_shadow_inf {R : Arith} (D : R.Bundle) {L : Form D.gen}
    (h : L ≤ D.form) {p} (hp : D.Rational p) :
    R.rk (D.sat p ⊓ D.shadow L).obj = rk p := by
  rw [← D.rank_fiber,D.fiber_inf,hp.fiber_sat,D.fiber_shadow h,inf_top_eq]
  rfl

private theorem d_bad {R : Arith} (D : R.Bundle) {L : Form D.gen}
    (h : L ≤ D.form) {p} (hp : D.d p = ⊥) :
    L.d p = ⊥ := by
  rw [Form.d,Bundle.d_eq_bot,Bundle.rational_rep_iff h,← Bundle.d_eq_bot]
  exact hp

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (A : T.Atlas) [A.Valid] (e : T.Active x) (r : T.Active y) (m : Move T x y)
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [A.Unit] [e.Valid] [r.Valid] [LookAPI] [ActiveTapeAPI]

variable {A e r m} [GammaAPI]

theorem Layer.degree {L : Form (e.F.bundle X).gen} {M} (h : Layer A e r m L M)
    (p : (T.prod I).pred X) :
    M.d (r.cut (m.emb p)) = (m.factor : EReal) * L.d (e.cut p) := by
  by_cases hp : (e.F.bundle X).Rational (e.cut p)
  · have hr := rational r m hp
    rw [hp.d_form_le_eq h.left,hr.d_form_le_eq h.right, ← EReal.coe_mul]
    refine congrArg _ ((twin_sat A r m hp).degree h.twin ?_)
    rw [rank_shadow_inf _ h.left hp,rank_shadow_inf _ h.right hr,
      e.rk_cut,r.rk_cut,m.emb.rk_app]

  have hp' := Bundle.d_eq_bot.mpr hp
  rw [d_bad _ h.left hp', EReal.mul_bot_of_pos (EReal.coe_pos.mpr m.factor_pos)]
  apply d_bad _ h.right
  rw [r.d_cut,m.d_emb,← e.d_cut,hp', EReal.mul_bot_of_pos (EReal.coe_pos.mpr m.factor_pos)]
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
