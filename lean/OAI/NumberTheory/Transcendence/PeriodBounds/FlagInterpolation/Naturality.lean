module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationSeparation

/-!
# Naturality in the index type

Supplementary property to ease changing coordinate index type on
direct sums. Compare LocalEstimates.BlockMatrices Reading.Needle ReSlot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

variable [Digit] [Arena.Facts] {Ω : Type} {B : Batch Ω} {t : Therm}

def Lamp.Natural (N : ℕ) (L : Lamp B t) : Prop :=
  ∀ {I J : Type} [Finite I] [Finite J] (e : I ≃ J) {X : Pack B.U I} {Y : Pack B.U J},
  X.Valid N → Y.wt = X.wt ∘ e.symm →
  (∀ r p v, v ∈ X.flag r p ↔ v ∘ e.symm ∈ Y.flag r p) →
  Y.Valid N ∧ (L.state X).creindex e = L.state Y

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
