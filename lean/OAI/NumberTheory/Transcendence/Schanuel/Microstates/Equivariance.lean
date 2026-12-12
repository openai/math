module

public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Action
public import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws
import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Shear
import OAI.NumberTheory.Transcendence.Schanuel.Register.Pairing
import OAI.NumberTheory.Transcendence.Schanuel.Register.BasisChange

/-!
# GL pairing via stretch and signed swap

Putting together the micro and macro sides of the pairing argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Microstates

open MovingFlags FullRegister

theorem Paired.of_estimates [DigitScale.Facts] [RepDistance] [GLAction] : Paired := by
  constructor
  · intro _ _ ι α β _ _ _ _ M x z g h hx hb he
    obtain ⟨f, rfl⟩ := matrixGerm_surjective M.U h
    have hy := Register.band_push (matrixGerm M.U g) hb
    exact hx.of_smallShear hy he.toInversePair
      (stretch_small hb hy g he.fwd (Register.arrow_push ..))
      (stretch_small hy hb f he.bwd (Register.arrow_push_inv he hb.lower))
  · intro _ _ ι α β _ _ _ _ M x z g h hx hb he
    obtain ⟨f, rfl⟩ := matrixGerm_surjective M.U h
    have hy := hb.turn he
    exact hx.of_smallShear hy.band he.toInversePair
      (stretch_wide hb hy g he.fwd (arrow_turn ..))
      (stretch_wide hy hb f he.bwd (arrow_turn_inv he hb))

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
