module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer.ConcentratedShifts
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.Obstruction
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankObstructionSetup
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ResidueRankStatement

/-!
# The scaled-counterexample obstruction

Choose a scale and degree range, construct an arithmetic arc for a small
scaled tuple, and combine its contact estimate with the rank obstruction.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open PeriodRelations Schanuel Schanuel.MovingFlags

/-- The contact and residue-rank estimates exclude every scaled counterexample. -/
public theorem NoScaledCounterexample.of_rank_obstruction
    [StateSpace.Facts] [ArithmeticArcs.HasControlledArcs]
    (packets : Kummer.Packets)
    (heat : PlaceComparison.GlobalCouplingExistence)
    (spacing : RankBounds.ExistsSeparatedDegrees)
    (write : RankEstimates.ResidueRankEstimates)
    (rigged : RankObstructionSetup)
    (obstruction : RankBounds.Obstruction) :
    NoScaledCounterexample := by
  intro p n hp z hard
  -- A scale and degree range can be chosen before scaling the tuple.
  obtain ⟨D, _, e, supply⟩ := packets z hard 1 zero_lt_one
  obtain ⟨d, R, hd, hdR, spaced⟩ := spacing D.clock.activity_pos n
  -- Scale the tuple so that it lies on an arithmetic arc with a common parameter.
  have hz : Counterexample p n z := by simpa using hard 0
  obtain ⟨j, tc, ht, hook⟩ :=
    ArithmeticArcs.HasControlledArcs.exists_controlledArc z hz.alg R (hd.trans hdR) e
  -- Choose an auxiliary prime and produce the coupled contact data.
  obtain ⟨L, hbig, hL⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact L.Prime := ⟨hL⟩
  have hLp := (show p < L from hbig).ne'
  obtain ⟨nu, u, v, tight, conic, adj⟩ := heat p
  obtain ⟨P, source, ⟨T⟩⟩ := supply j L hL hLp tc ht _ adj
  have hle : P.h ≤ n := by simpa using Fintype.card_le_of_injective P.sel P.sel_inj
  -- Use the arc contact estimate to obtain residue-rank constraints.
  obtain ⟨H⟩ := hook D.clock L P T.f T.degree T.size T.vanish
  obtain ⟨g, ready⟩ := write P T d R hd hdR H
  -- The resulting constraints contradict the separated-degree rank obstruction.
  let r := P.filteredTests T.w d R hd hdR
  obtain ⟨s, c, feasible⟩ :=
    rigged hLp P u v tight conic source T.w d R hd hdR g
  exact obstruction r s L P.h_pos hle spaced c.E
    (fun arc => linearGerm s.f.V (g.nominal c.sprite arc))
    c.large c.tame (ready s c.sprite c.E) feasible

end OAI.NumberTheory.Transcendence.PadicSchanuel
