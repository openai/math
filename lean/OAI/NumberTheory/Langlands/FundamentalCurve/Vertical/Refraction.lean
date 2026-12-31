module

import OAI.NumberTheory.Langlands.EN.EShift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.LayerTwist
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.LayerDegree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WitnessTwist
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move.MoveWeight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Spectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.HingeAPI

/-!
# Expression degree covariance at hinged center
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (A : T.Atlas) [A.Valid] {e : T.Active x} {r : T.Active y} (m : Move T x y)
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [A.Unit] [e.Valid] [r.Valid] [LookAPI] [ActiveTapeAPI]
    (d : e.Diagonal) [d.Good] {c : r.Diagonal} [c.Good] (hc : c.Hinged (m.shift x))

variable [GammaAPI]

include hc A
theorem refracts_of : Refracts d c m := by
  intro ι l X E p
  obtain ⟨q,h⟩ := (layer_twist A m d hc l E).exists
  have g := h.degree p
  rw [d_witness,d_witness,m.weight_pat,e.rk_cut,r.rk_cut,m.emb.rk_app,
    mul_assoc,EN.coe_mul_add_coe] at g
  apply_fun (· - (↑(m.factor * (q.weight * rk p)) : EReal)) at g
  rwa [EReal.add_sub_cancel_right,EReal.add_sub_cancel_right] at g

omit hc
variable (c) [HingeAPI]

theorem refracts_any : Refracts d c m := by
  obtain ⟨s,b,hs,hb,g⟩ := HingeAPI.hinged T y
  intro ι l X E p
  have h := refracts_of A .id c (g 1) (m.pat ∘ l) E (m.emb p)
  rw [show Move.id.pat ∘ m.pat ∘ l = m.pat ∘ l by ext; simp, Move.emb_id,
    show (Move.id (x := y) (T := T)).factor = 1 from scale_one, EReal.coe_one,one_mul] at h
  exact h.symm.trans (refracts_of A m d (g _) l E p)
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
