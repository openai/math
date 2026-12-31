module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ClockArc
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.BaseAmbient

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [SurveyCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
open WireSys Grid WinRead

variable [Clock.Tracks.Excesses]

namespace Port

variable (P : T.Port y i) (ζ : P.Pt)

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [Clock.Tracks.Excesses] in
private theorem trace {x x' : (T.prod J).pred X}
    (hx : (P.e.model.bundle X).Rational (P.e.cut x))
    (hx' : (P.e.model.bundle X).Rational (P.e.cut x')) (s : ℝ) :
    ζ.trace ((P.e.model.bundle X).sat (P.e.cut x) ⊔
      (P.e.model.bundle X).sat (P.e.cut x')).quot s =
    max s 0 * (T.prod J).mass X - rk ((P.read ζ s).sp x ⊔ (P.read ζ s).sp x') := by
  let a := (P.e.model.bundle X).sat (P.e.cut x) ⊔ (P.e.model.bundle X).sat (P.e.cut x')
  have k := ζ.len_face (-s) 0 (A := P.e.F X) a
  have eq : ((P.read ζ s).sp x ⊔ (P.read ζ s).sp x') = ζ.face (-s) 0 a := by
    rw [Place.Eval.face, (P.v.reduce_rightExact ..).sub_sup,
        ← P.v.canSpec.sp_of_sat _ _ hx, ← P.v.canSpec.sp_of_sat _ _ hx',
        RawPP.Hom.app_sup]
    rfl
  have mass : (P.e.F.bundle X).rank = (T.prod J).mass X := rank_map_wire P.e.emb X
  rw [width, zero_sub, neg_neg, mass] at k
  rw [eq]
  change _ = _ - (ζ.chamber (-s) 0).len (ζ.face _ _ _)
  rw [k, mul_comm, sub_sub_cancel]

public theorem eval : P.d.EvalLaws ζ where
  same s := Same.symm ((T.clock_tracks P.hi).same P ζ s)
  tangent := (T.clock_tracks P.hi).port_tangent P ζ
  trace {X x x'} hx hx' s := (P.trace ζ hx hx' s).trans <|
    congrArg (_ - ·) (((T.clock_tracks P.hi).same P ζ s)
      (.sup (.cut x) (.cut x')) id (id : ℝ → ℝ)).symm
  slope {X x x'} hx hx' := by
    have t := (T.clock_tracks P.hi).port_tangent P ζ
    have k := t.term_rk (.sup (.var x) (.var x')) id
    refine tendsto_nhds_unique_of_eventuallyEq (ζ.tendsto_trace_div _) (tendsto_const_nhds.sub k) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp
    rw [P.trace ζ hx hx', sub_div, max_eq_left hs.le, mul_div_cancel_left₀ _ hs.ne']

end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
