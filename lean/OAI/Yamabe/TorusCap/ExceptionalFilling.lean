module

public import OAI.Yamabe.CountTransfer.Hypotheses
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.CountTransfer.Integrality
import OAI.Yamabe.TorusCap.DegreeGluing.Compatibility
import OAI.Yamabe.TorusCap.Marking.MarkedCount
import OAI.Yamabe.TorusCap.ChamberDegree.Transfer
import OAI.Yamabe.CountTransfer.SummingSectors

/-!
The calibration on the filling with meridian multiplicity two determines the absolute
degree on the filling with multiplicity `8 * k + 3`.
-/

namespace OAI

namespace Yamabe.TorusCap
open Filter
open scoped Topology
open ChamberDegree DegreeGluing Chambers

public theorem exceptional_filling_degree (k : ℕ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ s : CountTransfer, s.index = k → s.Hypotheses ρ ε →
        RoundSphere.TopologicalSphere (s.filling .new) → s.SectorConditions → s.HasPredictedDegree := by
  filter_upwards [DegreeGluing.eventually_compatibleProblems k,
    Marking.ReferenceSolution.markedCount_eq_exteriorDegree k] with ρ hproduce hbridge
  filter_upwards [hproduce, hbridge] with ε hprod hcmp
  intro s hk hs hx hfeatures
  -- It suffices to establish the sector law.
  apply hs.hasPredictedDegree hx hfeatures
  intro e he
  have : Fact (e.bundle.Regular ⊤) := ⟨he.compatible.regular_bundle⟩
  let D := outsideData s e ρ
  have hw := hprod s hk hs.compatible hs.exterior e he
  -- Transmission recovers marked counts in terms of exterior counts.
  obtain ⟨je, hje⟩ := hcmp s hk hs e he hw
  refine ⟨D.weakDegree, D.active hw.exterior_hypotheses s.index,
    fun p t ht B v hm => (hje p t ht B v hm).1, ?_⟩
  -- Transport the signed exterior count from the active calibration label.
  intro exteriorPolarization hL hzero
  refine ⟨D.signedWeakDegree (je hL) active₂, D.natAbs_active hw.exterior_hypotheses _, ?_⟩
  intro t ht B v P hm hf
  exact ((hje _ t ht B v hm).2 exteriorPolarization hL P hf).trans
    (D.signedDegree_transport hw.exterior_hypotheses _ s.index hzero t ht)

end Yamabe.TorusCap

end OAI
