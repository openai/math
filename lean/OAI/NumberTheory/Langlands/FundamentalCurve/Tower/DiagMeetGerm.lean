module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagMeet
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagGerm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-!
# Germ formula for diagonal overlap
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open scoped Topology

variable [HaveUnaryGerm]

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
    [T.ProductLaws]

theorem diagMeet_germ (hi : i ≠ y) (γ : ReturnGerm B.P) (θ : PIndex B.P → T.Z)
    (hθ : Tendsto θ γ.filter (𝓝 (γ.theta T.sample))) (z : T.Z) (s : ℝ)
    (x a : T.unary.pred X) :
    Tendsto (fun h : PIndex B.P =>
      let m := deltaPrime h.2.1 * scale z
      let b := T.D.action.act (z * (θ h)⁻¹ * tauBack h.1) a
      h.2.2.overlap (B.prime h.2.1).canSpec (m*s) (B.R.ofN X) x.val b.val / m)
    γ.filter (𝓝 (T.diagMeet y i z s x a)) := by
  let V (Y) := T.unary.pred Y ⊕ T.unary.pred Y
  let d {Y} : V Y → (T.prod J).pred Y := Sum.elim (T.axis i).app (T.axis y).app
  let b (h : PIndex B.P) {Y} : V Y → T.unary.pred Y :=
    Sum.elim id (T.D.action.act (z * (θ h)⁻¹ * tauBack h.1)).app
  have t := T.diagLaws hi
  have c (u : PPTrial V Empty X) := T.unaryGermLaw hi γ θ hθ z s u d b (fun _ => 0)
    (by
      rintro Y (v | v)
      · exact .inl (T.axis_const hi.symm v)
      · exact .inr ⟨v,rfl⟩)
    (by
      rintro h Y (v | v)
      · exact ((t.tangent _).fixed (T.axis_const hi.symm v)).symm
      · exact (t.residue_axis _ v).symm)
  rw [diagMeet]
  dsimp only
  rw [← ((t.tangent z).good s).rk_top]
  refine ((c .top).sub (c (.sup (.cut (.inl x)) (.cut (.inr a))))).congr (fun h => ?_)
  dsimp only
  rw [Place.Eval.overlap_eq,gap, top_inf_eq, sub_div]
  rfl
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
