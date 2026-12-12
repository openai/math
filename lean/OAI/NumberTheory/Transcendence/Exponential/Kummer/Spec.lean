module

public import OAI.NumberTheory.Transcendence.Exponential.Kummer.Group
public import OAI.NumberTheory.Transcendence.Exponential.CharObstruction
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-! Path-system application for Kummer periods. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Kummer

/-- Character obstruction on a Kummer group at a Kummer matrix. -/
def Obstruction : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ℓ : ι → ℂ),
    (∀ i, Complex.exp (ℓ i) ∈ qbar) →
    LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ) →
    CharObstruction (group ι) (elt tatePeriodUnit ℓ)

end OAI.NumberTheory.Transcendence.Exponential.Kummer
