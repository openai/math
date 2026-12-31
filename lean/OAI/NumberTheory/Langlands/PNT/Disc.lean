module

public import OAI.NumberTheory.Langlands.PNT.DiffEst
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.FinPlace.Different
import OAI.NumberTheory.Langlands.DiffBound
import OAI.NumberTheory.Langlands.UnramPart

/-!
# Disc closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

theorem DiffEst.inputs : DiffEst.Inputs := by
  exact {
    finite := FinPlace.eventually_absDiffExp
    discr := FinPlace.natAbs_discr
    absolute := fun v => by
      rw [absRamIndex_eq _ v.p.val, FinPlace.ramIndex_padic_comp]
    unram := fun v h => by
      rw [absDiffExp_eq _ v.p.val, diffExp_eq_zero, FinPlace.ramIndex_padic_comp, h]
    diff_le := FinPlace.absDiffExp_le
  }

attribute [local instance] DiffEst.inputs

theorem pDiffLaws : PDiffLaws := DiffEst.laws
theorem discBound : DiscBound := DiffEst.disc
theorem awayDiscBound : AwayDiscBound := DiffEst.away

end OAI.NumberTheory.Langlands.PNT
