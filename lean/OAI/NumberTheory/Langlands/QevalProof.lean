module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.LMS.AggregateAPI
public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSep
import OAI.NumberTheory.Langlands.LMS.Echo
import OAI.NumberTheory.Langlands.LMS.Score
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SmallHullPoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnLMS

/-!
# Closed under measurable pasting

Via the score criterion (see `LMS.Score`).

A two-distance reading can be transported through any row map and
any embedding. EC lets us pull back readings for small extensions.
Hull descent extends this to arbitrary strong extensions (full trimmed).
QExtend therefore gives the criterion for points in bounded-slope rows.
Such coordinates separate evaluations by `EvalSep`.
-/

namespace OAI.NumberTheory.Langlands

namespace LMS

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  (T : LMS D) (F : RowFun C D) {A B : Row C}

theorem echo_pull (x : (T.pull F) A) (z : (T.pull F) B) :
    (T.pull F).echo x z = T.echo (A := F.row A) (B := F.row B) x z := by
  rw [echo, pull_mul, pull_mul, dist_act]
  rfl

theorem hears_pull (x : (T.pull F) A) (p) :
    (T.pull F).Hears x p ↔ T.Hears (A := F.row A) x p := by
  rw [hears_iff F.unitIso]
  refine exists_congr fun z => ?_
  rw [echo_pull]

theorem echo_cast {A B B' : Row D} (x : T A) (z : T B) (h : B = B') :
    T.echo x (h ▸ z : T B') = T.echo x z := by
  cases h
  rfl

theorem echo_act_left {A A' B : Row D} (i : A.Iso A') (x : T A) (z : T B) :
    T.echo (T.act i x) z = T.echo x z := by
  simpa only [act_refl] using echo_act i (.refl B) x z

end LMS

namespace ArithmeticIntersections.Arith

open Cardinal

variable [LMS.CompletionTheory.{0}] {R : Arith} {Λ : Cardinal} {v : R.Place} {A : Row R.B}

/-- Pull readings back from a small extension, fixing the point `x`. -/
theorem EC.hears_small (hc : R.EC Λ) {x : v.system A}
    {S : Arith} [Full S] [ht : Trimmed S] (hs : S.SizeLE Λ)
    (m : Map R S) (hm : m.Strong) {w : S.Place} (e : m.place v = w) {p}
    (hp : w.system.Hears (A := m.bundleR.row A) (m.loc e x) p) :
    v.system.Hears x p := by
  obtain ⟨f⟩ := hc.returns m hm ht hs
  have hl := hc.large.cof_gt
  obtain ⟨r, k, i, he⟩ := ((f.place_eq e hl).and ((f.isoC A.bdl.obj).and
    (f.back_loc e (aleph0_lt_continuum.trans hl) x))).exists
  rw [← he k i]
  exact ((LMS.hears_pull ..).mp (hp.map (r.loc k))).act _

omit [LMS.CompletionTheory] in
theorem seq_eq {S T : Arith} (m : Map R S) (n : Map S T) (A : Row R.B) :
    (m.seq n).bundleR.row A = n.bundleR.row (m.bundleR.row A) := by
  apply Row.ext
  · exact m.seq_bundle n.toAddMap A.bdl
  · rfl

/-- Pull readings back from any extension. -/
theorem EC.hears [HullAPI] (hc : R.EC Λ) {x : v.system A}
    {S : Arith} [Full S] [Trimmed S] (m : Map R S) (hm : m.Strong)
    {w : S.Place} (e : m.place v = w) {p}
    (hp : w.system.Hears (A := m.bundleR.row A) (m.loc e x) p) :
    v.system.Hears x p := by
  -- Probe in S can be on the image of our unit row.
  obtain ⟨z, hz⟩ := (LMS.hears_iff m.bundleR.unitIso).mp hp
  -- Insert a hull through which that probe descends.
  have := SmallHull.neBot S hc.large
  obtain ⟨u, ⟨g, hg, rfl⟩, hu⟩ := ((SmallHull.eventually_map hc.size m hm).and
    (SmallHull.eventually_local w z)).exists
  let v' := g.place v
  have e' : u.m.place v' = w := (g.seq_place ..).symm.trans e
  let B := g.bundleR.row 1
  obtain ⟨y, hy⟩ := hu v' e' B (seq_eq ..)
  -- Probe y gives the desired reading in the small extension.
  let x' : v'.system (g.bundleR.row A) := g.loc rfl x
  refine hc.hears_small u.size g hg rfl ((LMS.hears_iff g.bundleR.unitIso).mpr ⟨y, ?_⟩)
  have ex : w.system.act (g.seqBundleRow u.m A) ((g.seq u.m).loc e x) = u.m.loc e' x' :=
    g.seq_loc rfl _ e' e x
  change v'.system.echo x' y = p
  rw [← LMS.echo_embedding (u.m.loc e'), LMS.echo_pull, ← ex, hy,
    LMS.echo_cast, LMS.echo_act_left]
  exact hz

/-- Apply QExtend to an extension of the local system. -/
theorem EC.unitReturns [HullAPI] [QExtendAPI] (hc : R.EC Λ)
    (hr : R.Abounds) (hb : A.bdl.BoundedSlopes)
    (x : v.system A) :
    v.system.UnitReturns x := by
  intro T j z _
  have := hc.full
  have := hc.trimmed
  let F := R.bs.inclR
  let B := A.asBs hb
  let y : (v.system.pull F) B := x
  obtain ⟨S, _, _, m, hm, k, hk⟩ := QExtendAPI.extend hr (j.pull F)
  -- A reading at j(x) in T is also available on restriction.
  let p := T.echo (j x) z
  have hT : (T.pull F).Hears ((j.pull F) y) p :=
    (LMS.hears_pull ..).mpr ⟨z, rfl⟩
  -- Hence in the arithmetic extension, precisely at m(x).
  have hS := (LMS.hears_pull ..).mp (hT.map k)
  rw [hk B y] at hS
  -- Hence in the base.
  obtain ⟨w, hw⟩ := hc.hears m hm rfl hS
  exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

end ArithmeticIntersections.Arith

namespace ArithmeticIntersections

open Arith LMS

theorem sampleUnit [CenterAPI.{0}] [DichotomyAPI.{0}] [RevalueAPI.{0}] [EvalExtreme]
    {R : Arith} {v : R.Place} (e : v.Eval) :
    e.system.UnitScalar := by
  have := e.pure
  exact e.system.unitScalar

/-- Paste via reflection. -/
public theorem qeval_of [HullAPI] [QExtendAPI] [CenterAPI.{0}] [DichotomyAPI.{0}] [EvalExtreme]
    [HaveAggregation.{0,0}] :
    QevalAPI where
  unit := sampleUnit
  paste := by
    intro _ _ _ R Λ hc hr v
    have := hc.full
    apply Disintegration.Scalars.paste
    refine v.sections.scalars_of_returns sampleUnit ?_
    intro e f h
    obtain ⟨A, hb, hp, a, _, W, hw⟩ := Place.Eval.exists_reduction h
    let X : v.Lat (A.row hp).bdl := v.grow a 0 A W
    refine ⟨A.row hp, X.pt, hc.unitReturns hr hb X.pt,
      v.sections.continuous_rk X.good_pt, ?_⟩
    rw [X.rep_pt, X.rep_pt, e.rank_pt, f.rank_pt]
    rw [Ne, div_left_inj' (A.row hp).dim_ne_zero]
    change e.value (v.grow ..) ≠ f.value (v.grow ..)
    rw [e.value_grow, f.value_grow]
    exact fun h => hw (add_left_cancel h)

end ArithmeticIntersections
end OAI.NumberTheory.Langlands

