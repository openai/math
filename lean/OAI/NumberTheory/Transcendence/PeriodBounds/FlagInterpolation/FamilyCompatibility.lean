module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.LinearSymmetry
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.BandCompatibility

/-!
# Complex-family coherence at FullBand level

 Transfer as in FullBand.Label.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand

open Matrix Filter LimitStates

variable {I J Ω : Type} [Digit] [Core] {B : Batch Ω} [B.VanishingBatch] {t : Therm}

section

variable [StateSpace.TensorFacts]
variable [Finite I] [Finite J]

lemma cfamily_unit (x : Unit → ComplexBand B t Unit) :
    cfamily x = x () :=
  (BandFamily.Shows.cfamily fun i => (x i).shows).eq_of_eventuallyEq (x ()).shows
    (.of_forall fun _ => StateSpace.cfamily_unit _)

lemma cfamily_sum (x : I ⊕ J → ComplexBand B t Unit) :
    cfamily x = ctensor (cfamily fun i => x (.inl i)) (cfamily fun j => x (.inr j)) :=
  (BandFamily.Shows.cfamily fun i => (x i).shows).eq_of_eventuallyEq
    ((BandFamily.Shows.cfamily fun i => (x (.inl i)).shows).ctensor
      (BandFamily.Shows.cfamily fun j => (x (.inr j)).shows)) (.of_forall fun _ => StateSpace.cfamily_sum _)

lemma creindex_cfamily (e : I ≃ J) (x : I → ComplexBand B t Unit) :
    (cfamily x).creindex e = cfamily (fun j => x (e.symm j)) :=
  ((BandFamily.Shows.cfamily fun i => (x i).shows).creindex e).eq_of_eventuallyEq
    (BandFamily.Shows.cfamily fun j => (x (e.symm j)).shows) (.of_forall fun _ => StateSpace.creindex_cfamily e _)

end

variable [StateSpace.ComplexFacts] [Fintype I] [DecidableEq I]

lemma wire_diagonal_cfamily (x : I → ComplexBand B t Unit)
    {z : Ω → I → ℂ} (hz : ∀ᶠ ω in B.U, ∀ i, z ω i ≠ 0) :
    (cfamily x).wire (fun ω => diagonal (z ω)) =
      cfamily fun i => (x i).wire (fun ω => z ω i • 1) := by
  have hd : ∀ᶠ ω in B.U, IsUnit (diagonal (z ω)) :=
    hz.mono fun ω h => by simp [isUnit_iff_isUnit_det,h,Finset.prod_eq_zero_iff]
  have hu (i) : ∀ᶠ ω in B.U, IsUnit (z ω i • (1 : Matrix Unit Unit ℂ)) :=
    hz.mono fun ω h => by simp [isUnit_iff_isUnit_det,h]
  exact ((BandFamily.Shows.cfamily fun i => (x i).shows).wire hd).eq_of_eventuallyEq
    (BandFamily.Shows.cfamily fun i => (x i).shows.wire (hu i)) (hz.mono fun _ h => StateSpace.wire_diagonal_cfamily _ h)

end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand
