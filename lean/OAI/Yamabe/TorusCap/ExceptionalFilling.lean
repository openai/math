module

public import OAI.Yamabe.CountTransfer.Hypotheses
public import OAI.Yamabe.CountTransfer.Integrality
import OAI.Yamabe.TorusCap.DegreeGluing.Compatibility
import OAI.Yamabe.TorusCap.Marking.MarkedCount
import OAI.Yamabe.TorusCap.Cigar.TransmissionIdentities
import OAI.Yamabe.TorusCap.ChamberDegree.Transfer
import OAI.Yamabe.CountTransfer.SummingSectors

namespace OAI

/-!
The exterior degree is transported between the two fillings by comparing the marked sectors.
-/

set_option autoImplicit false

namespace Yamabe.TorusCap
open Filter
open scoped Topology
open ChamberDegree DegreeGluing Chambers

private theorem exterior_degree_transport (D : ExteriorData) (hD : D.DegreeHypotheses) :
    DegreeTransport D.weakDegree where
  active := (D.active hD).symm
  inactive h t ht ht' := by
    by_cases hint : D.weakDegree t = none
    · simp only [hint, Option.getD_none]
    have h2 : ∀ a ∈ inactive₂, D.weakDegree a ≠ none → D.weakDegree a = some 0 := by
      intro a ha ha'
      have hz := h a (Set.mem_insert_of_mem _ ha) (by
        rintro rfl
        obtain ⟨i, hi⟩ := ha.2.1
        apply hi
        fin_cases i <;> rfl)
      cases hopt : D.weakDegree a with
      | none => exact (ha' hopt).elim
      | some n =>
        rw [hopt] at hz
        exact congrArg some hz
    simp only [D.inactive hD h2 t ht ht' hint, Option.getD_some]

/-- After removing the holonomy guard, the sector hypotheses imply absolute degree two. -/
public theorem exceptional_filling_degree :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ s : CountTransfer, s.Hypotheses ρ ε → s.SectorConditions → s.HasDegreeTwo := by
  filter_upwards [DegreeGluing.eventually_compatibleProblems, Marking.ReferenceSolution.markedCount_eq_transmissionDegree] with ρ hproduce hjoint
  filter_upwards [hproduce, hjoint] with ε hprod hjnt
  intro s hsee hfeatures
  apply hsee.has_degree_two hfeatures
  intro e he
  have : Fact (e.bundle.Regular ⊤) := ⟨he.compatible.regular_bundle⟩
  have hw := hprod s hsee.compatible hsee.exterior e he
  refine ⟨(outsideData s e ρ).weakDegree, exterior_degree_transport _ hw.exterior_hypotheses, ?_⟩
  intro p t ht B v hm hfit
  obtain ⟨hcount, hoireflect⟩ := hjnt s hsee e he hw p t ht B v hm hfit
  exact hcount.trans ((hw.transmission p t ht).same hoireflect).symm

end Yamabe.TorusCap

end OAI
