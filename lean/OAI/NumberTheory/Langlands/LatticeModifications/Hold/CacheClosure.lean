module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.CacheAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Single
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Double
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FairFundAPI.FairFundClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsClosure

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Hold

theorem api : API := by
  obtain ⟨_, sail, _⟩ := PIT.sail_forth
  let := PIT.towKit
  let : Horizontal := ⟨fun h => (sail h).horizontal⟩
  let := Flight.FairFundAPI.proved
  exact {
    single := unary_pays
    double := binary_pays
  }

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
