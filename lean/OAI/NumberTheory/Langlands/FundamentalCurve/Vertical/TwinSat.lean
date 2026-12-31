module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Twin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move.MoveEmb
public import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Saturation of wire cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (A : T.Atlas) [A.Valid] (e : T.Active x) (r : T.Active y) (m : Move T x y)
    [B.Valid] [T.Valid]
    [A.Unit] [e.Valid] [r.Valid] [ActiveTapeAPI]

variable {e} {p : (T.prod I).pred X}

private theorem degree (hp : (e.F.bundle X).Rational (e.cut p)) :
    (r.F.bundle X).d (r.cut (m.emb p)) =
      ((m.factor * e.R.deg ((e.F.bundle X).sat (e.cut p)).obj : ℝ) : EReal) := by
  rw [r.d_cut,m.d_emb, ← e.d_cut,EReal.coe_mul,hp.d_eq]

theorem rational (hp : (e.F.bundle X).Rational (e.cut p)) :
    (r.F.bundle X).Rational (r.cut (m.emb p)) := by
  rw [← Bundle.d_ne_bot,degree r m hp]
  exact EReal.coe_ne_bot _

variable [SecondCountableTopology T.K] [LookAPI] [GammaAPI]

theorem twin_sat (hp : (e.F.bundle X).Rational (e.cut p)) :
    Twin A e r m ((e.F.bundle X).sat (e.cut p))
      ((r.F.bundle X).sat (r.cut (m.emb p))) := by
  have hr := rational r m hp
  intro w hw
  have b : e.R.chi w ((e.F.bundle X).sat (e.cut p)).obj ≤ rk (A.Γ x hw.le p) := by
    rw [(A.gammaLaws _ _).rank e, A.mult, one_mul, ← hp.capacity_sat]
    exact e.R.chi_le_capacity ..
  refine ⟨A.Γ x hw.le p, ⟨?_, by simpa using b⟩, ⟨?_, ?_⟩⟩
  · simpa using (looks A e 1 hw).gamma p (by simpa using hp)
  · obtain ⟨q,hq,k⟩ := m.gamma A hw.le p
    rw [← k, ← hq]
    exact (looks A r _ hw).gamma q (by rwa [hq])
  · have eq := EReal.coe_eq_coe_iff.mp (hr.d_eq.symm.trans (degree r m hp))
    rw [m.emb.rk_app,chi,eq,hr.rk_at_sat]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b m.factor_pos.le)
    rw [chi, hp.rk_at_sat]
    have rk : r.R.rank (r.cut (m.emb p)).obj = e.R.rank (e.cut p).obj :=
      (r.rk_cut _).trans ((m.emb.rk_app _).trans (e.rk_cut p).symm)
    rw [rk,mul_add,mul_comm w, mul_assoc]
    exact le_rfl
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
