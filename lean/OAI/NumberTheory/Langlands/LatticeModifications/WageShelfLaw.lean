module

public import OAI.CategoryTheory.Langlands.WindowTensor

public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.Dab
public import OAI.NumberTheory.Langlands.LatticeModifications.Surface.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook

/-!
# The ordinary-width saturation law
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac
set_option autoImplicit false

universe u

namespace Capsule

noncomputable abbrev dialTone [GenericKit.{0}] [Serre.Available.{u}]
    {I : Type u} {U : UFrame I}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    {sites : I → Type} (c : Capsule C sites) (h : c.Valid U) (v : Viewport U) :=
  (c.book h v).book.surface

end Capsule

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

/-- Saturation at a constant ceiling (ordinary width). Statement
parameter `ok` allows localization to some sector at the limit. -/
def Fleet.ShelfLaw (f : Fleet R p) (l : S.Scope p) (ok : l.Quake → Prop) : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {y} (r : Station I l y)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    (D : ∀ i, Vox R p (C i)) {v : Viewport U} {P A},
    (∀ i, f.has (D i)) →
    r.Valid U A → (∀ z ∈ A.slots, ok (r.v0.quake z)) → r.Live U P A →
    (∀ i, v.width i = 1) →
    ∀ hv,
    ((r.capsule D (f.gears S.chassis) P A).dialTone hv v).Shelf
      (r.Home U A) (r.s0.wage r.x P A)
end OAI.NumberTheory.Langlands.LatticeModifications
