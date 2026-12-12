module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicCrossing
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.PermutationCrossing

/-!
# Proof of cyclic crossing
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Crossing
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

public theorem Claims.of_prerequisites [OperatorBounds] : Claims where
  paths C e := by
    apply CrossingCriterion.paths
    constructor
    · intro X hx a b c d hab hcd
      exact (e.dist_ghz_sq hx hab hcd).trans (mul_comm ..)
    · intro X hx f a b c d hab hbc hcd
      exact CoreState.ext (e.ghz_ctrl (fun i => byKey (f i)) (fun _ _ => rfl)
        hx hx hab hbc hcd)

end OAI.NumberTheory.Transcendence.PeriodBounds.Crossing
