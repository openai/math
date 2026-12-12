module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SiteCosts

/-!
# Controls

Syntax for gate invariance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL

variable {ι : Type} {b : ChargeScale ι} {X Y : Safe b.arch}
  {S : Safe b.arch → Type*} [Wires S]

abbrev MaskRel (X : Safe b.arch) := ∀ i, X i → X i → Prop

/-- Relation on labels treated as indistinguishable. -/
def Through (m : MaskRel X) {Z : ι → Type*} (f : ∀ i, X i → Z i) : Prop :=
  ∀ i x y, m i x y → f i x = f i y

/-- A state with label and ghost register can control all unitary
operations through an indicated statistic on the labels. -/
def Guards (a : S (X ◇ Y)) (m : MaskRel X) : Prop :=
  ∀ g : ∀ i, X i → ComplexGL (Y i), Through m g → (∀ i x, Uni (g i x)) →
    run (glide (Tube.blocks g)) a = a

abbrev ExactKeys (a : S (X ◇ Y)) := Guards a (fun _ => Eq)

/-- Fixed by label scalars of modulus one. -/
def FilteredBounds (a : S X) : Prop :=
  ∀ p, (∀ i j, (p i j).re = 0) →
    run (glide (bend p)) a = a

def Haar (a : S X) : Prop :=
  ∀ g : Tube X, (∀ i, Uni (g i)) → run (glide g) a = a

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
