module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.ForwardAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Stock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.GapEvalAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import OAI.NumberTheory.Langlands.Stabilizers
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.WspLaws.WspEval
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel

/-! Tangential motions from compact-point stabilizers. -/

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open FundamentalCurve ArithmeticIntersections.Arith

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid] [HaveStabilizers]
  [HaveSpectrum] [HaveCompact] [EvalGapKit] [TangentAPI] [Stock]

abbrev full : T.Level := .full

theorem tangent (p : Nat.Primes) (e : (B.prime p).Eval) :
    ∀ z ∈ ((full T).compactPt (some p) e).asPlacePt.D, Tangent T p e z := by
  let L := full T
  let x := L.compactPt (some p) e
  intro z hz X a ha
  have fix : z • x = x := hz
  let s : Specialization (B.prime p) := B.P.spec p
  have : s.Good := (Stock.places B Set.univ).spec (Set.mem_univ p)
  have he : L.D.restrictSpec e.point = x.pt.toPoint :=
    (L.point_compactPt (some p) e).symm
  have stab : T.D.TanStab s e z :=
    (L.structured.tanStab_iff s he z).mpr (congrArg Tower.Level.CompactPt.pt fix)
  let A := B.R.ofN X
  let b := T.D.eval z a
  have lim := e.tendsto_tanDist s A a b
  rw [show e.tanDist s A a b = 0 from stab X a ha] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  change e.winDist s A r a b = e.dx (s.sp 0 r A a) (s.sp 0 r A b) / r
  rw [e.winDist_duration,show width 0 r = r by simp [width,hr.le]]
  exact (mul_div_cancel_left₀ _ hr.ne').symm

public theorem stabilizedCore : Stabilized T where
  of_point v x hx := by
    have h : x.asCompactPt.label = some v.p :=
      x.asCompactPt.label_eq_rational.trans (congrArg _ hx)
    have r : x.asCompactPt ∈ Set.range ((full T).compactPt (some v.p)) := by
      rw [(full T).range_compactPt]
      exact h
    obtain ⟨e,he⟩ := r
    use e
    rw [show x = ((full T).compactPt (some v.p) e).asPlacePt from he.symm]
    exact tangent T v.p e
  of_eval v e := by
    let x := (full T).compactPt (some v.p) e
    refine ⟨x.asPlacePt, ?_, tangent T v.p e⟩
    exact Place.ratEquiv.injective (x.label_eq_rational.symm.trans
      ((full T).label_compactPt (some v.p) e))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
