module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Gales
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-! # Gale law on a fleet -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

open CategoryTheory.Langlands

set_option autoImplicit false
universe u

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

def Cyclones (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type u} (U : UFrame I)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    (D : ∀ i, Vox R p (C i)), (∀ i, f.has (D i)) →
    ∀ {y} (r : Station I l y) (A : Badges), r.Valid U A →
      ∀ P, r.Gales U A P (r.capsule D (f.gears S.chassis) P A)

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet

