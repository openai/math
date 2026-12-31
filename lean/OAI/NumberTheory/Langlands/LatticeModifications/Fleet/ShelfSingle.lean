module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw

/-! # Shelf law: single-slot part -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

def Fleet.ShelfSingle (f : Fleet R p) (l : S.Scope p) (ok : l.Quake → Prop) : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {y} (r : Station I l y)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    (D : ∀ i, Vox R p (C i)) {v : Viewport U} {P A},
    (∀ i, f.has (D i)) →
    (∃ k, A.slots = {k}) →
    r.Valid U A → (∀ z ∈ A.slots, ok (r.v0.quake z)) → r.Live U P A →
    (∀ i, v.width i = 1) →
    ∀ hv,
    ((r.capsule D (f.gears S.chassis) P A).dialTone hv v).Shelf
      (r.Home U A) (r.s0.wage r.x P A)
end OAI.NumberTheory.Langlands.LatticeModifications
