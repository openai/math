module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Venue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel
public import OAI.NumberTheory.Langlands.Digit.Moves

/-!
# Physical venue
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands ArithmeticIntersections.Meters EN Digit

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

variable {p : ℕ} [Fact p.Prime]

abbrev asPrime (p : ℕ) [Fact p.Prime] : Nat.Primes := ⟨p, Fact.out⟩

namespace Venue

local notation "F" => Tilt p (Cp p)

/-- The venue recognizes passive analytic readings of this physical model. -/
def Recognizes (V : Venue p) (m : PhysicalModel (asPrime p) V.geo) : Prop :=
  ∀ {A : Type} [Finite A] [Nonempty A]
    (D : ALab finiteKit) [PPower p D] (e : Lab.Gate D.lab (Lab.ofFinite A))
    (u : Set (BLine F)) (_ : IsOpen u)
    (L : F → DShell p D),
    (∀ (S : Study F) (O : Set (BLine F)), IsOpen O → O ⊆ u → O ⊆ S.region →
      S.RegOn O id → MovesOn S O L) →
    ∀ x ∈ u, V.admits x (fun z ↦ push e (m.read D (L z)))

/-- The allowed venues. -/
def Physical (V : Venue p) : Prop :=
  ∃ (m : PhysicalModel (asPrime p) V.geo) (w : ℝ), m.Valid w ∧ V.Recognizes m

end Venue

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
