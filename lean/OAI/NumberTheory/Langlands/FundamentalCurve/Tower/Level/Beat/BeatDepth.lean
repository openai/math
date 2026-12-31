module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RangeBeat.RangeBeatEval
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain

/-! Beat depths on horizontal bundles -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {L : T.Level} {a b : ℝ} {v : Option Nat.Primes}
  {A D : L.H.Bundle} {f : Mor A.obj D.obj}

abbrev Beat (L : T.Level) (v : Option Nat.Primes) (a b : ℝ)
    (A D : L.H.Bundle) (f : Mor A.obj D.obj) : Prop :=
  RangeBeat (L.horiz false).realize.toMap (B.compact v) a b A D f

namespace Beat

theorem invRat (h : L.Beat v a b A D f) :
    D.Rat A h.iso.iso.inv :=
  Bundle.Rat.inv (A.strict_map D f).rat

theorem invDomain (h : L.Beat v a b A D f) :
    D.domain A h.iso.iso.inv = f.range := by
  rw [← Bundle.Rat.im_eq_domain (show A.Rat D h.iso.iso.hom from (A.strict_map D f).rat)]
  exact A.im_map D f

variable [TraceKit B.R] [L.WindowDepth]

theorem lower_depth [Spot B.R] (h : L.Beat v a b A D f)
    (x : L.CompactPt) (hx : x.label = v) :
    a ≤ x.depth A D h.iso.iso.hom := by
  subst v
  have hs := (x.strictAt_iff _).mp ((A.strict_map D f).strictAt x.point)
  rcases le_or_gt a 0 with ha|ha
  · exact ((EReal.coe_nonpos.mpr ha)).trans hs

  have q : x.q A D (A.map D f) a = 0 := by
    rw [x.q_pos (A.strict_map D f).rat ha, Bundle.im_map]
    unfold CompactPt.trace
    rw [h.trace ha x.eval, sub_self, zero_div]
  exact (x.eval.spot.q_eq_zero (x.eval.spot.strict_iff.mpr hs) ha).mp q

theorem upper_depth (h : L.Beat v a b A D f)
    (x : L.CompactPt) (hx : x.label = v) :
    -↑b ≤ x.depth D A h.iso.iso.inv := by
  subst v
  rw [x.pole h.invRat h.killed.1, h.invDomain]
  exact h.done x.eval

theorem away_depth (h : L.Beat v a b A D f) (x : L.CompactPt)
    (hx : (B.compact v).Coprime (B.compact x.label)) :
    0 ≤ x.depth D A h.iso.iso.inv := by
  rw [← neg_zero, ← EReal.coe_zero, x.pole h.invRat le_rfl, h.invDomain]
  exact h.away hx x.eval
