module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crafts
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotRights
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet

/-!
# Three raw pressure laws for boxes

`Opens` supplies the lower witness at long depth.
`Chisels` and `Ends` supply slope and terminal-contact data, yielding
the interface `Crafts`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

open CategoryTheory.Langlands

open MGL
set_option autoImplicit false

universe u

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

def Opens (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ shape B n, ∃ Ω, (∀ x, Ω x ∈ nhds 1) ∧
    ∀ {I : Type u} (U : UFrame I)
      {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
      [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
      [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
      (D : ∀ i, Vox R p (C i)), (∀ i, f.has (D i)) →
      SlotRights l U D (f.gears S.chassis) shape B n Ω


def Chisels (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type u} (U : UFrame I)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    (D : ∀ i, Vox R p (C i)), (∀ i, f.has (D i)) →
    ∀ {y} (r : Station I l y), r.Chisel U (r.TapeTests U D)

def Ends (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type u} (U : UFrame I)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    (D : ∀ i, Vox R p (C i)), (∀ i, f.has (D i)) →
    ∀ {y} (r : Station I l y) (A : Badges) (k : ℕ) (b : Badge),
      A.slots = {k} → r.Valid U A → r.Fast U A k b →
      ∀ (d : Drum S I) q P t, d.Good r U t →
      ∀ g, 0 < g → r.Terminal U A k b g (d.capsule r D q P A t)
        (d.capsule (r.tip (Pi.single b g)) D q P A t).cut

lemma crafts {f : Fleet R p} {l : S.Scope p} (hc : f.Chisels.{u} l) (he : f.Ends.{u} l)
    {I : Type u} (U : UFrame I)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    (D : ∀ i, Vox R p (C i)) (hD : ∀ i, f.has (D i)) :
    Crafts U D l :=
  ⟨hc U D hD, he U D hD⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet

