module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagMeet
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.Ballot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.AddrLat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.SeepOverlap

/-!
# Integral seepage from overlap lengths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

namespace Active.Diagonal

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
    [Base.BallotAPI] [HaveDiagActual]
    {e : T.Active y} [e.Valid] (d : e.Diagonal) [d.Good] [e.R.TraceKit]

theorem seepage (hi : i ≠ y) (b : Profile T.K) {x a : T.unary.pred X}
    (hx : (e.model.bundle X).Rational (e.cut (T.axis i x)))
    (ha : (e.model.bundle X).Rational (e.cut (T.axis y a)))
    (hm : ∀ᵐ z ∂kappa T.K, T.diagMeet y i z (b z) x a =
      b z * (T.unary.mass X - Ranked.rk a)) :
    (e.model.bundle X).sat (e.cut (T.axis i x)) ≤
      (e.model.bundle X).sat (e.cut (T.axis y a)) ⊔
        (e.model.bundle X).shadow (d.negative i hi b +ᵥ (e.model.bundle X).form) := by
  let L := d.lines i hi
  obtain ⟨U,hU,c,hc⟩ := L.fits b
  change _ ≤ _ ⊔ (e.model.bundle X).shadow (L.negative b +ᵥ _)
  rw [← hc]
  have h : c ≤ 0 := hc.le.trans (L.negative_le b)
  change _ ≤ _ ⊔ (e.model.bundle X).dark c.form
  rw [← Bundle.eclipse_top _ h]
  refine Tint.seeps_of_trace h
    (fun ζ _ _ => (Base.BallotAPI.ballot _).sup _ _ ζ) ha ?_
  filter_upwards [L.addr_ae hm,(L.address U hU).depth_ae b] with ζ hm he
  rw [L.depth_lat hc, he, sup_comm, (d.evalLaws ζ).trace hx ha]
  refine hm.trans ?_
  have k : Ranked.rk (e.cut (T.axis y a)) = Ranked.rk a :=
    (e.emb.rk_app _).trans ((T.axis y).rk_app a)
  rw [k,(T.axis y).mass_eq,e.emb.mass_eq,wireOver,TFun.wireSys,
    WireSys.mass_pull,WireSys.mass_ofCategory]
  rfl

end Active.Diagonal
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
