module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Dual
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Lag
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Edge
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Black
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Region
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Joins
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Pairing
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Solid.Couture
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Warehouse.Finish
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.StageUp

import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Ledger.Rental

/-! Assembling all venue laws from a stage at the bottom level. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Tower.Level Watch

private lemma Venue.Solid.bills [SlopeTensor B.R] {D : Venue L}
    (P : D.Solid) {r} (H : D.Ledger r) : D.Bills where
  mass_lim := P.mass_limit
  bill_lim {f _} h M := by
    refine ⟨P.trace_integrable M h.2.1, ?_⟩
    obtain ⟨Y,m,b,e⟩ := L.H.cover' M
    have : IsBundle Y := ⟨b⟩
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    refine squeeze_zero (fun _ => abs_nonneg _)
      (fun n => H.rental (A := Bundle.of Y) (f n) e h.2.1) ?_
    simpa using (P.frays h).const_mul (Bundle.of Y).rank

variable [B.Valid] [T.Valid] [HaveSpectrum] [HaveCompact] [SlopeTensor B.R]
    [EvalPointKit B.R] [TotalOnKit B.R]
    [Gauge.CompleteReplica B.R]
    [RankQuotients.{0}] [ChamberGrade] [EvalRank]
    [∀ v : B.R.Place, v.canSpec.Good] [RangeAPI] [ResolutionAPI false]

lemma Venue.Playing.laws [L.H.IsDense] [Wind L] {D : Venue L} (P : D.Playing) :
    D.Laws := by
  have d : D.Live := ⟨P.running P.reads,P.cheap⟩
  have t := d.trialLaws d.pins
  have s := d.solid
  obtain ⟨_,h⟩ := d.ledger
  have w : D.Warehouse (Venue.baseMap L) := s.correspondence.warehouse (s.bills h)
  exact ⟨P.toPlays,s.toFunded,s.toHeights,d.endpoints,t,t.wireTrialLaws,
    s.pairing,w.toCorrespondence,w.toBills,onOrbit,d.pins,w.ideals,fun c =>
      ⟨c, P.weight c, P.cont c, P.onto c, P.imageLaw c, P.read_slope c, d.read c⟩,
    _,s.residual h⟩

theorem Stage.pageant [∀ L : T.Level, Wind L]
    [BasedUniqueAPI] [TowerCompletionAPI] [SecondCountableTopology T.K]
    [∀ M : T.Level, M.H.IsDense] [Subsingleton L.K]
    (least : ∀ M, L ≤ M)
    {p : Set L.Pt → B.R.Place} (s : Stage p) :
    ∃ D : (M : T.Level) → Venue M,
      (∀ M, (D M).Laws) ∧ (∀ {M N} (h : M ≤ N), (D M).Joint (D N) h) := by
  choose D k e using fun M => Venue.playing_of_stage (s.up (least M))
  have d (M) := (k M).laws
  refine ⟨D,d,?_⟩
  intro M N h
  refine (d M).joint (d N) h (fun V _ => ?_)
  rw [e,e]
  unfold standsUp
  rw [show restrictPt (least N) = restrictPt (least M) ∘ restrictPt h from
    funext fun _ => (restrictPt_trans ..).symm,
    image_comp, (surjective_restrictPt h).image_preimage]

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
