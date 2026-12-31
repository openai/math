module

import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowTransition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Fabric
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat

/-!
# Rational passage through limits and invariants
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac

open Shadow Tower Filter
open scoped _root_.Topology

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
  [T.high.CoreScores]

/-- The full horizontal cuts fixed by K are scalar horizontal. -/
def Veil : Prop :=
  ∀ (X : B.R.N) (p : B.R.wires.pred X), T.high.D.sub.mem p →
    (∀ k : T.K, T.high.D.eval (1,k) p = p) →
    T.low.D.sub.mem p

variable [ResolutionAPI false]

theorem scalar [T.low.CoreScores] [T.WireTransition] (v : Veil T)
    {x} (r : T.high.score.rat x) (f : ∀ k : T.K, T.high.score.tr (1,k) x = x) :
    T.low.score.rat x := by
  obtain ⟨w,p,rfl⟩ := T.high.frame_good.toSound.cover x
  have y := (T.high.frame_good.pres w).rat_iff.mp r
  apply (T.low.frame_good.pres w).rat_iff.mpr
  obtain ⟨r,a⟩ := (T.high.wireRat_iff p).mp y
  refine (T.low.wireRat_iff p).mpr ⟨r,v _ _ a (fun k => ?_)⟩
  have h : T.high.arrowTr (1,k) p = p := T.high.frame_good.inj w
    (((T.high.frame_good.pres w).tr _ y).symm.trans (f k))
  rw [← WireTransition.arrowTr_graph T.high y,h]

omit [ResolutionAPI false] in
private lemma closed_depth {R : Arith} [R.Spot] {v : R.Place} (e : v.Eval)
    (A : R.Bundle) (r : ℝ) {f} (hr : A.Rat A f)
    (g : ℕ → Mor A.gen A.gen) (d : ∀ n, -↑r ≤ e.depth A A (g n))
    (t : Tendsto (fun n => (len _).rk (g n - f)) atTop (𝓝 0)) :
    -↑r ≤ e.depth A A f := by
  let l := Spot.spot e
  have shift : A.Rat (A.shift v r) (aid _) := by
    have h := l.strict_iff.mp (l.strict_integral (Bundle.integral_aid A))
    refine l.depth_rat ?_
    rw [l.depth_shift_target]
    exact ((EReal.bot_lt_coe r).trans_le ((zero_add _).symm.le.trans (add_le_add h le_rfl))).ne'
  have a : A.Rat (A.shift v r) f := by simpa only [Mor.seq_aid] using hr.seq shift
  have b (p : Mor A.gen A.gen) :
      e.Strict A (A.shift v r) p ↔ -↑r ≤ e.depth A A p := by
    rw [l.strict_iff,l.depth_shift_target]
    rw [← (EReal.addLECancellable_coe r).add_le_add_iff_right (b := -↑r)]
    rw [← EReal.coe_neg,← EReal.coe_add,neg_add_cancel,EReal.coe_zero]
  exact (b _).mp (l.closed_strict g (fun n => (b _).mpr (d n)) a t)

theorem closedPole [T.ApertureRules] [B.R.Spot] {p} (e : Evaluations B p) (r : ℝ)
    (w : B.pool.Word) {x} (m : x ∈ B.model.onWord w.rows)
    (h : T.high.score.rat x) (g : ℕ → B.model.R)
    (mem : ∀ n, g n ∈ B.model.onWord w.rows)
    (bound : ∀ n, (T.ambientAperture e).pole r (g n))
    (lim : Tendsto (fun n => T.high.score.rank (g n - x)) atTop (𝓝 0)) :
    (T.ambientAperture e).pole r x := by
  let s := T.high.frame_good.toSound
  obtain ⟨y,rfl⟩ := s.exists_put w m
  have hy := (T.high.frame_good.pres w).rat_iff.mp h
  choose a ha using fun n => s.exists_put w (mem n)
  simp_rw [← ha] at bound
  refine (ApertureRules.pole ..).mpr ?_
  refine closed_depth e _ _ ((T.high.wireRat_iff y).mp hy).1
    (fun n => B.R.ng.map (a n)) (fun n => (ApertureRules.pole ..).mp (bound n)) ?_
  let c := T.high.wires.size w.baseObj
  have l := lim.mul_const c
  rw [zero_mul] at l
  refine l.congr (fun n => ?_)
  rw [← ha, ← s.sub,(T.high.frame_good.pres w).rank]
  have : 0 < c := Wires.word_pos (W := T.high.wires) w
  exact inv_mul_cancel_right₀ this.ne' (T.high.wires.score.rank (a n - y))
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
