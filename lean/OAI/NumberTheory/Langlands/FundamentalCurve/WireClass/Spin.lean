module

public import OAI.NumberTheory.Langlands.PointDeck
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Orbit
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import Mathlib.Tactic.Linarith

/-!
# Spin

Action context over a deck. Proves continuity, probe equicontinuity,
and transport of the shadings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith WireSys
open scoped Ac

variable {R : Arith} [R.NeutralTensor] (W : WireClass R)
  {G : Type} [Group G] [TopologicalSpace G] (D : R.wires.SubRightAct G)

open Filter Topology

omit [TopologicalSpace G] in section

abbrev turn (z : G) := W.translate D false z

abbrev rotate (z : G) {X} (u : (W.board D.sub X).Cut) := (W.turn D z).cut u

end

structure Spin : Prop extends W.Body D.sub where
  turns (z : G) {X} (u : (W.board D.sub X).Cut) :
    W.showCut D.sub (W.rotate D z u) =
    D.eval z (X := W.toN X) (W.showCut D.sub u)
  ranked (z : G) : (W.turn D z).Ranked
  action : D.IsContinuous

theorem spin [ResolutionAPI false] [RegularResolutionAPI] [BasedTestAPI]
    [BasedLiftAPI false]
    (E : R.wires.SubRightAct (TimeGroup G)) (r : E.sub.Regular)
    (s : E.ScalesDegree) (c : E.IsContinuous) : W.Spin E := by
  have h := W.body E.sub r
  have eq := W.translate_realize h.good.toValid s
  refine ⟨h, eq, fun z => ?_, c⟩
  have k := BasedTestAPI.scales_rank (W.turn E z).toBasedAddMap (r := 1)
    h.valid.generates.generic (by
      intro X p
      rw [one_mul]
      change rk ((W.turn E z).cut p) = rk p
      rw [← W.display_rk, ← W.display_rk E.sub p]
      change rk ((W.deck E.sub).realize.cut _) = _
      erw [eq, E.eval_of_mem z (h.has p)]
      exact (E.action.act z).rk_app _)
  exact fun X => (k X).trans (one_mul _)

namespace Spin

variable {W D} (s : W.Spin D)

abbrev act (z : G) : W.space D.sub → W.space D.sub := (s.ranked z).spec

variable {X : W.N} {p q : (W.ofN X).Cut}

include s in
theorem rotate_one (u : (W.board D.sub X).Cut) : W.rotate D 1 u = u :=
  (W.display D.sub).injective ((s.turns 1 u).trans (D.eval_one (s.has u)))

include s in
theorem continuous_rotate (u : (W.board D.sub X).Cut) :
    Continuous (fun z => W.rotate D z u) :=
  (W.display D.sub).isEmbedding.isInducing.continuous_iff.mpr
    ((s.action.eval _).congr (fun z => (s.turns z u).symm))

include s in
theorem rotate_own (z : G) (hp : W.Has D.sub p) :
    W.rotate D z (W.own D.sub p) = W.own D.sub (D.eval z (X := W.toN X) p) := by
  apply (W.display D.sub).injective
  erw [s.turns, s.show_own hp, s.show_own (D.eval_mem ..)]


theorem shade_act (z : G) (x : W.space D.sub) (hp : W.Has D.sub p) (hq : W.Has D.sub q) :
    W.shade D.sub (s.act z x) p q = W.shade D.sub x
      (D.eval z (X := W.toN X) p) (D.eval z (X := W.toN X) q) := by
  unfold shade
  rw [← s.rotate_own z hp, ← s.rotate_own z hq]
  exact (W.turn D z).spGap_cut (s.ranked z) x (s.see _) (s.see _)

theorem generic (z : G) : s.act z (Point.generic _) = Point.generic _ :=
  Point.ext fun _ => (s.ranked z).rk_eq _

include s in
theorem gauge_turn {Y} (g : ArrowGauge Y (W.board D.sub X)) (z : G) {a c}
    (ha : IsProbe a c) :
    a ((W.turn D z).c Y) = c * g.size - readGap a
      ((W.board D.sub X).sat (W.rotate D z g.u)) ((W.board D.sub X).sat (W.rotate D z g.v)) :=
  (g.read ((s.ranked z).probe ha)).trans
    (congrArg _ ((W.turn D z).gap_cut ha.read g.ru g.rv))

private theorem gap_bound {T : Arith} {A : T.Bundle} {u v r t : A.Cut}
    (hu : A.Rational u) (hv : A.Rational v) (hr : A.Rational r) (ht : A.Rational t)
    {a : T.C → ℝ} (ha : IsProbe a 1) :
    readGap a (A.sat u) (A.sat v) - readGap a (A.sat r) (A.sat t) ≤
      dist u r + dist v t := by
  have gap_le_dist (p q : A.Cut) : gap p q ≤ dist p q := gap_le_rdist p q
  linarith only [ha.read.gap_triangle (A.sat u) (A.sat r) (A.sat v),
    ha.read.gap_triangle (A.sat r) (A.sat t) (A.sat v),
    ha.gap_sat_le hu hr, ha.gap_sat_le ht hv, gap_le_dist u r, gap_le_dist t v, dist_comm v t]

variable [IntervalAPI]

include s in
theorem uniform (Y : (W.deck D.sub).H.C) (z : G) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ a, IsProbe a 1 →
      |a ((W.turn D w).c Y) - a ((W.turn D z).c Y)| < ε := by
  obtain ⟨X, ⟨g⟩⟩ := s.toBody.gauge Y
  let f (w) := dist (W.rotate D w g.u) (W.rotate D z g.u) +
    dist (W.rotate D w g.v) (W.rotate D z g.v)
  have c : Continuous f :=
    ((s.continuous_rotate _).dist continuous_const).add
      ((s.continuous_rotate _).dist continuous_const)
  filter_upwards [c.continuousAt (x := z) (gt_mem_nhds (show f z < ε by simpa [f]))]
    with w (hw : f w < ε) a ha
  rw [s.gauge_turn g w ha, s.gauge_turn g z ha, sub_sub_sub_cancel_left, abs_lt]
  have ru (w) : (W.board D.sub X).Rational (W.rotate D w g.u) :=
    (W.turn D w).rational_cut g.ru
  have rv (w) : (W.board D.sub X).Rational (W.rotate D w g.v) :=
    (W.turn D w).rational_cut g.rv
  constructor
  · exact neg_lt.mp (by rw [neg_sub]; exact (gap_bound (ru w) (rv w) (ru z) (rv z) ha).trans_lt hw)
  · refine (gap_bound (ru z) (rv z) (ru w) (rv w) ha).trans_lt ?_
    rw [dist_comm, dist_comm (W.rotate D z g.v)]
    exact hw

include s in
theorem small (Y : (W.deck D.sub).H.C) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in 𝓝 (1 : G), ∀ a, IsProbe a 1 →
      |a ((W.turn D w).c Y) - a Y| < ε := by
  obtain ⟨X, ⟨g⟩⟩ := s.toBody.gauge Y
  filter_upwards [s.uniform Y 1 ε he] with w hw a ha
  have e := s.gauge_turn g 1 ha
  rw [s.rotate_one, s.rotate_one, ← g.read ha] at e
  rw [← e]
  exact hw a ha

theorem continuous : Continuous (Function.uncurry s.act) := by
  refine Point.continuous_iff.mpr (fun Y => continuous_iff_continuousAt.mpr fun p =>
    Metric.tendsto_nhds.mpr fun ε he => ?_)
  have c : Continuous (fun z : G × W.space D.sub => z.2 ((W.turn D p.1).c Y)) :=
    (Point.continuous_apply _).comp continuous_snd
  filter_upwards [continuousAt_fst.eventually (s.uniform Y p.1 _ (half_pos he)),
    Metric.tendsto_nhds.mp (c.tendsto p) _ (half_pos he)] with z hz hz'
  exact (dist_triangle _ (z.2 ((W.turn D p.1).c Y)) _).trans_lt
    ((add_lt_add (by rw [Real.dist_eq]; exact hz z.2 z.2.probe) hz').trans_eq (add_halves ε))


theorem one (x) : s.act 1 x = x := by
  apply s.toBody.shade_ext
  intro X p q hp hq
  rw [s.shade_act _ _ hp hq, D.eval_one hp, D.eval_one hq]

theorem mul (z w x) : s.act (z * w) x = s.act z (s.act w x) := by
  apply s.toBody.shade_ext
  intro X p q hp hq
  erw [s.shade_act _ _ hp hq, s.shade_act _ _ hp hq, D.eval_mul, D.eval_mul]
  exact (s.shade_act _ _ (D.eval_mem ..) (D.eval_mem ..)).symm

theorem equicont (s : WireClass.all.Spin D) : D.Equicont where
  small := s.small
  acts := D.actsPoint_of s.act ⟨s.one, s.mul, s.generic, s.continuous⟩ (fun _ _ _ => rfl)

theorem actPoint (s : WireClass.all.Spin D) (z x) : D.actPoint z x = s.act z x :=
  Point.ext (s.equicont.acts z x)

end Spin
end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
