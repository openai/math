module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Lattice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.LocalDepth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.OrbitLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Flag
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Plug

/-! All ideal assertions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L} {S : Arith} {ι : Map L.H S}

namespace Warehouse
open Gauge Filter Topology
variable
    (P : D.Warehouse ι)
include P

variable [SlopeTensor S] [TotalOnKit S] [Grid L]

lemma lock {V v r} (c : D.Visit ι V v r) {s : ℝ} (hs : 0 ≤ s) :
    D.ideal ι (flag V s) = v.lock s := by
  have a := flag_cone c.cell.measurable c.cell.finite hs
  let I := D.ideal ι (flag V s)
  have lt : (fun e : v.Eval => e.loss I.quot) = fun _ => ENNReal.ofReal s := by
    apply MeasureTheory.Measure.eq_of_ae_eq (μ := v.law)
    · have ae : ∀ᵐ e ∂v.rawLaw, r e ∈ V :=
        c.push.quasiMeasurePreserving.ae (ae_restrict_mem c.cell.measurable)
      rw [Place.ae_rawLaw] at ae
      filter_upwards [ae,P.local_depth a c] with e he h
      simpa [I,flag,he] using h
    · exact I.continuous_loss _
    · exact continuous_const
  have h : I ≤ v.lock s := by
    rw [← below_ideals,below_lock_iff _ hs]
    intro e
    have k := I.trace_quot e s
    rw [show e.loss _ = ENNReal.ofReal s from congrFun lt e,min_self] at k
    change S.unit.rank * s ≤ e.trace I.quot s
    rw [show S.unit.rank = 1 from S.rank_unit,one_mul]
    exact (ENNReal.ofReal_le_ofReal_iff (e.trace_nonneg ..)).mp k.ge
  refine Ideal.eq_of_mass_le h ?_
  rw [show I.mass = _ from P.mass a,Place.mass_lock _ hs,flag,
    integral_indicator c.cell.measurable,setIntegral_const,smul_eq_mul,Measure.real,
    ← c.weight, ENNReal.toReal_ofReal v.weight_pos.le,mul_comm]

lemma ideals : D.Ideals ι where
  toIdealLaw := P.law
  takes := (Gauge.unitFare ι).takes
  limit := P.limit
  depth := P.local_depth
  order := P.order
  sup := P.ideal_sup
  inf := P.ideal_inf
  shift c ht := ⟨flag_cone c.cell.measurable c.cell.finite ht,
    (congrArg Ideal.form (P.lock c ht)).trans (Place.form_lock _ ht)⟩
  integral a M := by
    obtain ⟨f,g,h,t⟩ := P.receipt ι a
    refine ⟨(P.bill_lim h M).1, ?_⟩
    refine tendsto_nhds_unique ((P.lands h (ships t)).bill _)
      ((P.bill_lim h M).2.congr fun n => ?_)
    rw [(Gauge.unitFare ι).bill (ships t n) (.refl _),one_mul]

end Warehouse
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
