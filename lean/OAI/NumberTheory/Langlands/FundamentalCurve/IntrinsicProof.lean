module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsIntrinsic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Carriage.FlowPacket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Area.Pool
import OAI.NumberTheory.Langlands.FundamentalCurve.TensorDerivative

/-! Relative intrinsic comparison. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith _root_.MeasureTheory Set

public theorem Gauge.Tight.cost {R S : Arith} [SlopeTensor S]
    {i : Map R S} {v : S.Place} {g : Gauge R} {s t}
    (h : g.Tight i.toTMap v s t) (ht : 0 ≤ t) :
    R.deg g.U.quot / v.weight ≤ t * g.B.rank := by
  rw [← i.deg_eq, ← h.spends, div_le_iff₀' v.weight_pos]
  refine ciSup_le fun a => ?_
  rw [deg_reduce_trace]
  refine mul_le_mul_of_nonneg_left ?_ v.weight_pos.le
  refine le_trans ?_ (show ∫ _ : v.Eval, t * g.B.rank ∂v.law ≤ _ by simp)
  refine integral_mono ((Place.Eval.continuous_trace ..).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _) ?_
  intro e
  dsimp only
  let Y := i.c g.U.quot
  calc
    _ ≤ e.trace Y t := (ENNReal.ofReal_le_ofReal_iff (e.trace_nonneg ..)).mp
      ((e.trace_le_loss ..).trans (h.between e).upper)
    _ ≤ _ := by
      rw [mul_comm]
      exact (e.trace_bounds _ ht).2.trans (mul_le_mul_of_nonneg_right
        ((Area.Backdrop.ofTMap i.toTMap i.rank_eq).gauge_slope_le ..) ht)

namespace Carriage

open MeasureTheory.Langlands

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  {W : WireClass B.R} {U : B.R.wires.Sub} (D : Carriage T W U)
variable {B' : Base} [B'.R.NeutralTensor] [B'.Valid] {T' : Tower B'} [T'.Valid]
  {W' : WireClass B'.R} {U' : B'.R.wires.Sub} (E : Carriage T' W' U')

variable (F : TFun (W.journal U).R.C (W'.journal U').R.C)

variable {D E F}

structure Firm (D : Carriage T W U) : Prop extends D.Schedule where
  ready : D.Ready
  normal : D.H.Normal
  openH : IsOpen (D.H : Set T.K)

variable (a : D.Alignment E F) (d : D.Firm) (e : E.Firm)

include d in
omit [T.Valid] in
theorem funded [SlopeTensor B.R] [HavePaid] (v) :
    Area.Funded (W.journal U).realize.toMap (B.compact v) := by
  intro s t hs hst
  obtain ⟨g,hg⟩ := HavePaid.tight d.ready.paid v hs hst
  refine ⟨g, fun x => ?_, hg.cost (i := (W.journal U).realize.toMap) (hs.trans hst).le⟩
  conv_rhs => rw [(hg.between x).lower, max_eq_left hs.le]

local instance {R : Arith} : MeasurableSpace (Point R) := borel _
local instance {R : Arith} : BorelSpace (Point R) := ⟨rfl⟩

include d e

omit [B.Valid] [T.Valid] [B'.Valid] [T'.Valid] in
theorem flow_points (t x) :
    a.points (E.flow t x) = D.flow t (a.points x) := by
  obtain ⟨i,j,hi,hj,h⟩ := a.aligns t
  refine Point.ext fun X => ?_
  rw [a.point, flow, flow, d.coords hi, e.coords hj, a.point]
  exact x.iso (h X).some.symm

variable [HaveCompact]

theorem locus (v x) :
    a.points x ∈ W.locus U v ↔ x ∈ W'.locus U' v := by
  rw [d.locus_flow d.normal d.openH, e.locus_flow e.normal e.openH,
      Point.isGeneric_iff, Point.isGeneric_iff]
  erw [← a.generic, a.points.injective.eq_iff]
  have : D.marks (a.points x) = E.marks x := by
    simp_rw [marks, ← flow_points a d e, a.points.injective.eq_iff]
  rw [this]
  rfl

variable [HaveTimetable] [SlopeTensor B.R] [SlopeTensor B'.R]

variable [EvalPointKit B.R] [EvalPointKit B'.R]

theorem couple (v) :
    Area.Couple F (W.journal U).realize.toMap (W'.journal U').realize.toMap
      (B.compact v) (B'.compact v)
      (W.entry U v) (a.points ∘ W'.entry U' v) where
  equiv := a.toWindowEquiv
  left := funded d v
  right := funded e v
  weight := by rw [HaveCompact.weight, HaveCompact.weight]
  cp := d.cont_entry v
  cq := a.points.continuous.comp (e.cont_entry v)
  onto := by
    rw [range_comp]
    change W.locus U v = a.points '' W'.locus U' v
    ext y
    obtain ⟨x,rfl⟩ := a.points.surjective y
    rw [locus a d e, a.points.injective.mem_set_image]
  law := by
    rw [mapOrZero_eq_map (a.points.measurable.comp (e.cont_entry v).measurable).aemeasurable,
      ← Measure.map_map a.points.measurable (e.cont_entry v).measurable, ← e.orbitMeasure_eq_map v]
    have pkt := d.packet d.normal d.openH v
    exact FlowBalance.uniqueness pkt (d.law d.normal d.openH v)
      ((e.law e.normal e.openH v).map _ pkt (flow_points a d e) (locus a d e v))
  match_pt {x y} h X := by
    change W.entry U v x = a.points _ at h
    rw [← y.point_apply, ← x.point_apply]
    exact congrArg (fun p : W.spec U => p X) h.symm
  descent {x y} h Y t := by
    have : W'.entry U' v x = W'.entry U' v y := a.points.injective h
    rw [← e.evaluate v x, ← e.evaluate v y, this]

theorem agree : D.Agreement E F a where
  locus := locus a d e
  length {v x} hx X s := by
    have h := (locus a d e v x).mpr hx
    exact ((couple a d e v).trace ((W.view_spec U h).trans
      (congrArg a.points (W'.view_spec U' hx)).symm) X s).symm
  total v X := ((couple a d e v).total X).symm

omit d e in
public theorem compare
    (dr : D.Ready) (dn : D.H.Normal) (dOpen : IsOpen (D.H : Set T.K))
    (er : E.Ready) (en : E.H.Normal) (eOpen : IsOpen (E.H : Set T'.K)) :
    D.Agreement E F a :=
  agree a
    ⟨(HaveTimetable.timetable T).schedule dr, dr, dn, dOpen⟩
    ⟨(HaveTimetable.timetable T').schedule er, er, en, eOpen⟩

end Carriage
end OAI.NumberTheory.Langlands.FundamentalCurve
