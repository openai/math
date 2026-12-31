module

public import OAI.NumberTheory.Langlands.FRep.WeightSpectrum.Spectrum
public import OAI.NumberTheory.Langlands.FRep.Recognized

/-!
# Weight spectrum over the rationals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- Weight range sought. -/
def spanWeights (X : FRep (QpBar p) (AbsGal F)) (β : ℝ) : Set ℤ :=
  {z | ∃ w : ℕ, w = z ∧ (w : ℝ) ≤ 2 * β ∧ (X.BigGoodPrime p → w = 0)}

def QPurity : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal ℚ)}
    {ι : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)}
    [Normal ℚ E] {β : ℝ},
    X.TraceOK → X.Recognized ι E β →
      X.WeightSpectrum {v | X.BigGood v} (spanWeights X β)

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
