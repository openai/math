module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Bulletin

/-!
# Gate service at a fleet
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape
open Author

open scoped Ac
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} [Serre.Available.{0}]

def Broadcast (x : Tape P D) (H : Fleet R p) (d : Iris.Dealer S) : Prop :=
  ∀ {I : Type} {U : UFrame I} {b : Album x U} {y} (a : Persona b y),
    b.H = H → U.CI → a.Playing →
      ∀ j : ℚ, 0 < j → ∀ Ω, 0 < Worth.mass Ω Ω →
        Stamen.KilnBeacon d a.cab a.curtain j Ω

end OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape
