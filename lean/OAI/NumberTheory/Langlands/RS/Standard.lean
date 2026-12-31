module

public import OAI.NumberTheory.Langlands.RS.Balance
import OAI.NumberTheory.Langlands.GlobalCharacterTheory
import OAI.NumberTheory.Langlands.ConductorBasic
import OAI.NumberTheory.Langlands.TensorFourier
import OAI.NumberTheory.Langlands.FourierUltra

/-! Closure: Standard. -/

public section

namespace OAI.NumberTheory.Langlands.RS

variable (F : Type) [Field F] [NumberField F]

theorem haveStandard : ∃ ψ : AddCharacter (Adele F), Standard ψ := by
  have hg := Adele.stdCharacter_isGlobal F
  refine ⟨_, hg, Adele.stdCharacter_loc, hg.loc_ne_one, ?_, ?_⟩
  · filter_upwards [hg.eventually_conductor_eq_zero] with v hv
    refine ⟨hg.loc_ne_one _, hv, by rw [AddCharacter.conductor_inv, hv], ?_⟩
    rw [← Adele.stdCharacter_loc]
    exact AddCharacter.haar_integers_eq_one (hg.loc_ne_one _) hv
  · intro _ _ hΦ
    exact hΦ.fourier hg

end OAI.NumberTheory.Langlands.RS
