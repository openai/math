module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Front
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
public import OAI.NumberTheory.Langlands.DiscriminantBound
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.EchoProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.PulseProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.TapeProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Wind
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.PairMobilityClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Walk
import OAI.Combinatorics.Langlands.MatchClosure
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.NumberTheory.Langlands.Panel.PanelSplitProof
import OAI.ArithmeticGeometry.Langlands.SparseClosure

/-!
# Recurrence step, except for major separators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open ArithmeticGeometry.Langlands Combinatorics.Langlands

set_option autoImplicit false

open PNT

theorem front [SharpPrimeTheorem] [DiscBound]
    (i : Incidence.IncidenceTheorem) (r : Restr.RestrictionThm) : Speaker := by
  let := Panel.bookAPI
  let := Panel.splitAPI
  exact @speaker _
    (pulse_proof (echoTheorem sparsePadding RankMotion.pairMobility)
      sparseMatching RankMotion.walkTheorem)
    (tapeTheorem i r)

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
