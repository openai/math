module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StandardWritten
public import OAI.NumberTheory.Langlands.ReversalNeutral
public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.Depth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain

/-!
# Standard background test agreement under reversal
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Tower

variable {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R}

structure OpValues {X Y : B.R.NG} (f : Mor X Y) {X' Y' : E.R.NG} (f' : Mor X' Y')
    {p : Nat.Primes} (e : Evaluations B p) (e' : Evaluations E p) : Prop where
  depth : e'.depth (E.R.ofNG X') (E.R.ofNG Y') f' = e.depth (B.R.ofNG X) (B.R.ofNG Y) f
  q : (B.R.ofNG X).Rat (B.R.ofNG Y) f →
    ∀ d, e'.q (E.R.ofNG X') (E.R.ofNG Y') f' d = e.q (B.R.ofNG X) (B.R.ofNG Y) f d
  read (a : ℝ) : -↑a ≤ e.depth (B.R.ofNG X) (B.R.ofNG Y) f →
    ∀ d, e'.qShift (E.R.ofNG X') (E.R.ofNG Y') f' a d =
      e.qShift (B.R.ofNG X) (B.R.ofNG Y) f a d

abbrev AmbientRat {B : Base} {X Y : B.R.NG} (f : Mor X Y) :=
  (B.R.ofNG X).Rat (B.R.ofNG Y) f

structure OpLedger (h : B.Dual E r) : Prop where
  eval (p : Nat.Primes) : ∃ i : Evaluations B p ≃ Evaluations E p,
    ∀ e, (h.prime p).Matches e (i e)
  rank {X Y : B.R.NG} (f : Mor X Y) : E.R.rkNG (r.ngAnti.f.map f) = B.R.rkNG f
  rat {X Y : B.R.NG} (f : Mor X Y) : AmbientRat (r.ngAnti.f.map f) ↔ AmbientRat f
  height {X Y : B.R.NG} (f : Mor X Y) : AmbientRat f →
    E.arrowHeight (r.ngAnti.f.map f) = B.arrowHeight f
  values {X Y : B.R.NG} (f : Mor X Y) {p} {e e'} (m : (h.prime p).Matches e e') :
    OpValues f (r.ngAnti.f.map f) e e'

theorem opLedger (h : B.Dual E r)
    [TangentAPI] [HaveCanSpec] [EvalSimplex] [B.R.Spot] [E.R.Spot] : OpLedger h where
  eval p := ⟨(h.prime p).evalHomeo.toEquiv, (h.prime p).matches_eval⟩
  rank f := r.norm_reverse (B.R.ng.map f)
  rat {X Y} f := r.rat_graph (B.R.ofNG X) (B.R.ofNG Y) f
  values {X Y} f {p} {_ _} m := by
    let s := (B.prime p).canSpec
    let t := (E.prime p).canSpec
    let x := B.R.ofNG X
    let y := B.R.ofNG Y
    exact ⟨m.reversal_depth s t x y f, m.reversal_q s t x y f, m.reversal_qShift s t x y f⟩
  height {X Y} f hf := by
    let x := B.R.ofNG X
    let y := B.R.ofNG Y
    change x.Rat y f at hf
    have hz : (x.bip y).deg = 0 := (B.R.neutral_ofNG (bip X Y)).deg
    have d := r.d_graph x y f
    rw [hz, EReal.coe_zero, sub_zero, hf.d_graph, ((r.rat_graph ..).mpr hf).d_graph] at d
    exact congrArg Neg.neg (EReal.coe_eq_coe_iff.mp d)

mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Written OAI.NumberTheory.Langlands.FundamentalCurve.Standard.written_spec

set_option backward.isDefEq.respectTransparency.types false in
theorem OpLedger.written {h : B.Dual E r} (l : OpLedger h)
    {X Y : B.R.NG} (S : Retained) (f : ℝ → Mor X Y) :
    Written S (fun t => r.ngAnti.f.map (f t)) ↔ Written S f := by
  choose i hi using l.eval
  rw [written_spec, written_spec]
  have rat : (∀ t, AmbientRat (r.ngAnti.f.map (f t))) ↔ ∀ t, AmbientRat (f t) :=
    forall_congr' fun t => l.rat (f t)
  unfold AmbientRat at rat
  rw [rat]
  refine and_congr_right fun hf => ?_
  have hh t := l.height (f t) (hf t)
  have hd t p e := (l.values (f t) (hi p e)).depth
  have hq t u p e := (l.values (f t - f u) (hi p e)).q ((hf t).sub (hf u))
  simp only [← Contra.map_sub, l.rank, hh, (i _).surjective.forall, hd, hq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
