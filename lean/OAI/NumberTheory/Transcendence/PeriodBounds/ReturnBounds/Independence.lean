module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.InitialApproximation
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Independence from separation

Includes adaptation after `Stellar.indep` in Schanuel.PolynomialGap.Gap,
PadicSchanuel.Approximation.AlgebraicApproximation.

This builds on the proof of the return bounds.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Filter

public theorem InitialCoordinates.of_prerequisites : InitialCoordinates := by
  intro σ F _ _ κ hκ a hs E _
  have hai : AlgebraicIndependent ℤ a := by
    apply algebraicIndependent_iff.mpr
    intro P hP
    by_contra hn
    obtain ⟨K,hK,hsize⟩ := (hs.and_eventually
      ((tendsto_rpow_atTop hκ).eventually (eventually_size P))).exists
    have := (Real.exp_pos _).trans (hK P hn hsize)
    rw [hP,norm_zero] at this
    exact lt_irrefl _ this
  have := (IsFractionRing.isAlgebraic_iff' ℤ ℤ ℚ).mp inferInstance
  exact (hai.extendScalars ℚ).extendScalars E

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
