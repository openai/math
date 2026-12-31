module

public import OAI.NumberTheory.Langlands.Recording.Record
public import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.Normalized

/-! Concrete matching motion. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording

open CategoryTheory.Langlands

open scoped Ac
open Equiv

variable {C : Ac.{0}} [Tensor C] {I S : Type} [Finite I] [Finite S]
  {A B : Room I C}

/-- Run one pair operator per position, according to a matching. -/
def slotMap (π : Perm I) (f : ∀ i, Mor (A.pair i (π i)) (B.pair i (π i))) :
    Mor A.slot B.slot :=
  (A.pairUp π).hom ≫ₐ tAllMap f ≫ₐ (B.pairUp π).inv

def slotIso (π : Perm I) (f : ∀ i, IsoA (A.pair i (π i)) (B.pair i (π i))) :
    IsoA A.slot B.slot :=
  (A.pairUp π).trans ((tAllIso f).trans (B.pairUp π).symm)

variable (X : S → C)

def bySector {W Z : C} (f : ∀ _ : S, Mor W Z) : Mor (bipro X ⊗ₒ W) (bipro X ⊗ₒ Z) :=
  ((tRight W).biproIso X).hom ≫ₐ bipro.map (fun s => X s ◁ₐ f s) ≫ₐ
  ((tRight Z).biproIso X).inv

def bySectorIso {W Z : C} (f : ∀ _ : S, IsoA W Z) :
    IsoA (bipro X ⊗ₒ W) (bipro X ⊗ₒ Z) :=
  ((tRight W).biproIso X).trans ((bipro.iso (fun s =>
    (IsoA.refl (X s)).tensor (f s))).trans ((tRight Z).biproIso X).symm)

variable (p : S → Perm I)

/-- Matched action of an array, conditional on the sector. -/
def matched (f : ∀ i j, Mor (A.pair i j) (B.pair i j)) :
    Mor (bipro X ⊗ₒ A.slot) (bipro X ⊗ₒ B.slot) :=
  bySector X (fun s => slotMap (p s) (fun i => f i (p s i)))

def matchedIso (f : ∀ i j, IsoA (A.pair i j) (B.pair i j)) :
    IsoA (bipro X ⊗ₒ A.slot) (bipro X ⊗ₒ B.slot) :=
  bySectorIso X (fun s => slotIso (p s) (fun i => f i (p s i)))

lemma matchedIso_hom (f : ∀ i j, IsoA (A.pair i j) (B.pair i j)) :
    (matchedIso X p f).hom = matched X p (fun i j => (f i j).hom) := rfl

variable {X} [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]

/-- The concrete matching motion. -/
def matchMotion (F : Score (Sb (bipro X))) : Motion I C where
  cost A f :=
    open Classical in
    if h : A.Auto f then
      (Record.propagate A F).nd2
        ((matchedIso X p (fun i j => (h i j).iso)).score (Record.propagate A F))
    else 0

end OAI.NumberTheory.Langlands.Recording
