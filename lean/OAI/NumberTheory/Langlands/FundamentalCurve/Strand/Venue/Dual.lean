module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Warehouse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Splits
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Shift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Folds
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Drift

/-! Joint assertions from using the same spots at two levels. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Tower.Level WireSys.SubRightAct Watch

lemma Laws.warehouse (P : D.Laws) : D.Warehouse (baseMap L) :=
  ⟨P.toBills, P.toCorrespondence, fun a => (P.ideals.limit a _).mpr rfl⟩

private lemma read_other (p : D.Laws) {V} (c : Cell V)
    {x : L.Pt} {v : B.R.Place} (h : v = D.spot V) (e : v.Eval)
    (eq : x.toPoint = L.tangent e) (X s) :
    D.trace x X s = e.trace ((realizer L).c X) s := by
  subst v
  rw [show x = D.inlet _ e from Pt.injective (eq.trans (p.tangent c e).symm),p.read c]

private lemma wire_other (p : D.Laws) {U} (c : Cell U)
    {x : L.Pt} {v : B.R.Place} (h : v = D.spot U) (e : v.Eval)
    (eq : x.toPoint = L.tangent e)
    {V : B.R.N → Type} {I : Type} {X : B.R.N}
    (d) (t : PPTrial V I X) (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age) :
    D.wireTrialLen x d t y age =
      e.trialLen v.canSpec d B.R.nIncl t (fun j => L.D.sub.incl (y j)) age := by
  subst v
  rw [show x = D.inlet _ e from Pt.injective (eq.trans (p.tangent c e).symm),p.wireTrialLen_read c]

variable [B.Valid] [T.Valid] [HaveSpectrum] [HaveCompact]
    [ResolutionAPI false] [BasedUniqueAPI]
    [RankQuotients.{0}] [ChamberGrade] [EvalRank] [SlopeTensor B.R]
    [∀ v : B.R.Place, v.canSpec.Good] [RangeAPI] [L.H.IsDense]
    {M : T.Level} {E : Venue M}

theorem Laws.joint (P : D.Laws) (Q : E.Laws) (h : L ≤ M)
    (same : ∀ V, Cell V → E.spot (restrictPt h ⁻¹' V) = D.spot V) :
    D.Joint E h := by
  have r := folds_restrictPt h
  have locate (x) : ∃ V, Cell V ∧ E.spot (E.base x) = D.spot V := by
    obtain ⟨c,i⟩ := r.cell_post (Q.chosen x)
    exact ⟨_,c,(congrArg E.spot i).symm.trans (same _ c)⟩
  have sight (x) : (restrictPt h x).toPoint = L.tangent (E.eye x) := by
    rw [toPoint_restrictPt, ← restrict_tangent h,
      ← Q.tangent (Q.chosen x),Q.sample]
  have pull (i) (a : L.D.sub.IsInclusion M.D.sub i) : D.Pulls E h i := by
    have fare := Gauge.unitFare i.toMap
    have tr (x X s) : E.trace x (i.c X) s = D.trace (restrictPt h x) X s := by
      obtain ⟨_,c,u⟩ := locate x
      exact ((E.eye x).trace_iso ((commutes a).some.c.app X) s).trans
        (read_other P c u _ (sight x) X s).symm
    refine ⟨tr,fare.takes, fun k => k.transfer P.toHeights r.preserving fare tr, ?_⟩
    intro _ _ _ _ x d F t y age
    simpa using P.pins.relay E i.toTMap i.rank_eq zero_lt_one
      (x := restrictPt h x) (y := x) (by simpa using tr x) d F t y age
  refine ⟨r.preserving,r.cell_pre, fun c => same _ c,pull, ?_, ?_⟩
  · intro _ _ _ x d t y z age agree
    obtain ⟨_,c,u⟩ := locate x
    rw [wire_other P c u _ (sight x)]
    simp only [agree]
    rfl
  · intro p hp
    obtain ⟨i,a⟩ := (quotientPoints h).exists_inclusion
    obtain ⟨f,j⟩ := P.seq hp
    choose k t using fun n => (pull i a).takes (f n)
    choose l u using fun n => Q.ideals.takes (k n)
    have s : Ships (baseMap L) f l := fun n =>
      ((Gauge.unitFare i.toMap).sent (t n)).seq
        (fun X => ⟨((commutes a).some.c.app X).symm⟩) (ships u n)
    exact (Q.warehouse.lands ((pull i a).divisor j t) (ships u)).unique
      (P.warehouse.lands j s)

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
