module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationSeparation

/-!
# Displacements tolerate exponential errors

 Following Estimates G10. Bounded matrices and
their inverses (conditioned changes of frame). We state
entrywise bounds; operator norm hypotheses in particular suffice.
`DisplacementContinuity` includes both an estimate on actual metric-space
representatives and equality in macro order (so one can also
measure the macroscopic squared displacements without ambiguity).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

variable {Ω I : Type} [Fintype I] [DecidableEq I]

/-- Conditioned frames with bound T. -/
def Firm (u : Ultrafilter Ω) (T : ℝ) (g : Ω → Matrix I I ℂ) : Prop :=
  0 ≤ T ∧ ∀ᶠ ω in u, IsUnit (g ω) ∧ ∀ i j, ‖g ω i j‖ ≤ T ∧ ‖(g ω)⁻¹ i j‖ ≤ T

namespace Station

variable [Digit] {B : Batch Ω} {t : Therm}

/-- Explicit representatives of the transformed assignment. -/
def AdaptedOrientations.result {S : Station B t} (X : S.AdaptedOrientations I) (g : Ω → Matrix I I ℂ) : ComplexBandFamily B t I :=
  let x := BandFamily.cfamily (fun i => S.W.raw (X.deg .plus i, X.deg .minus i))
  x.wire (g * X.frame)

end Station

def DisplacementContinuity : Prop :=
  ∃ _ : Arena.Facts, ∀ [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t}
    {S : Station B t} {P σ}, S.Pitched P σ →
    ∀ {I : Type} [Fintype I] [DecidableEq I]
      (X : S.AdaptedOrientations I) (T D : ℝ) (g h : Ω → Matrix I I ℂ),
      max (σ (Nat.card I)) 0 < D →
      Firm B.U T X.frame → Firm B.U T g → Firm B.U T h →
      (∀ᶠ ω in B.U, ∀ i j, ‖g ω i j - h ω i j‖ ≤ Real.exp (-D * S.K.height ω)) →
      (X.result g).Shows (X.total.wire g) ∧
      (X.result h).Shows (X.total.wire h) ∧
      (∀ᶠ ω in B.U,
        dist (X.result g ω) (X.result h ω) ≤
        2 * ((Nat.card I : ℝ)^4 * T^3) *
          Real.exp ((σ (Nat.card I) - D) * S.K.height ω)) ∧
      X.total.wire g = X.total.wire h

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
