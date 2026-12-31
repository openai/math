module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagGap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagEval
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recital
public import OAI.NumberTheory.Langlands.PointEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalReading

/-! # Reading coherent objects at an evaluation -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open ArithmeticIntersections Arith Filter TimeGroup
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J} {X : B.R.N}

namespace Active.Diagonal.EvalLaws

variable [RankQuotients.{0}] {e : T.Active y} {d : e.Diagonal}
    {hi : i ≠ y} {U : Profile.Cell T.K} {hU : 0 < U.size}
    {ζ : (d.box i hi U hU).Eval}
    (h : d.EvalLaws ζ)

variable {R : Arith} {F : TFun B.R.N R.B}
    (see : ∀ {X}, (F.bundle X).Cut → (T.prod J).pred X)
    (m : BasedTMap F e.F) (hm : m.Ranked)
    (hs : ∀ {X} (u : (F.bundle X).Cut), m.cut u = e.cut (see u))

include h hm hs

theorem trace_recital [e.R.TraceKit] (s : ℝ) :
    Recital F (max s 0) (fun u v => T.dGap y i (d.addr ζ) s (see u) (see v))
      (fun M => ζ.trace (m.c M) s) where
  probe := hm.probe (ζ.probe_trace s)
  gap {X u v} hu hv := by
    have hu' := m.rational_cut hu
    have hv' := m.rational_cut hv
    rw [hs] at hu' hv'
    have r := h.trace hv' hv' s
    rw [sup_idem] at r
    rw [m.gap_cut (ζ.read_trace s) hu hv, hs, hs, (ζ.read_trace s).gap_eq]
    refine (congrArg₂ (· - ·) r (h.trace hu' hv' s)).trans ?_
    rw [dGap, gap_eq]
    simp only [sup_idem, sub_sub_sub_cancel_left]

theorem point_recital [EvalPointKit e.R] :
    Recital F 1 (fun u v => T.rGap y i (d.addr ζ) (see u) (see v)) (hm.spec ζ.point) where
  probe := (hm.spec ζ.point).probe
  gap {X u v} hu hv := by
    change readGap (fun M => ζ.point (m.c M)) _ _ = _
    have hu' := m.rational_cut hu
    have hv' := m.rational_cut hv
    rw [hs] at hu' hv'
    have r := h.slope hv' hv'
    rw [sup_idem, sup_idem] at r
    rw [m.gap_cut ζ.point.read hu hv, hs, hs, ζ.point.read.gap_eq, ζ.point_apply,
      ζ.point_apply]
    refine (congrArg₂ (· - ·) r (h.slope hu' hv')).trans ?_
    rw [rGap, gap_eq, sub_sub_sub_cancel_left]

end Active.Diagonal.EvalLaws
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
