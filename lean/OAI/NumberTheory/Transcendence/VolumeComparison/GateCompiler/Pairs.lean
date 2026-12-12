module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Base

/-!
# Two-endpoint syntax

For unfilled and filled versions of the midpoint machinery.
This small part is on cable states (before gates),
distinguishing active and spectator; putting the endpoint
states themselves and the spectator midpoint on the books.

As in the earlier `Skip.LocalMidpoint` (pre-sorting version;
especially its `SeedLeaf`) and `Skip.Convoy`;
extracting some of those patterns here.
Credits as in Recipe, Convoy (also see those files for the
variants of filling).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit CAT PeriodBounds Equiv
local infixr:35 " ◇ₛ " => Reg.prod

variable {ι : Type}

/-- Pairing of cables, on an active register X and a spectator register A. -/
structure PairedExpression (X A : Reg ι) where
  cable : Bool → Cable (X ◇ₛ A)
  spectator : ∀ [OperatorBounds] (C : PriceSystem ι), Hall C (A.safe C.mood)

/-- Pure spectator version, e.g., an equalization or temperature filler. -/
structure SideExpression (A : Reg ι) where
  cable : Bool → Cable A
  spectator : ∀ [OperatorBounds] (C : PriceSystem ι), Hall C (A.safe C.mood)

variable {X Y A B : Reg ι}

namespace PairedExpression

/-- Cable endpoints have midpoint the product with spectator. -/
def Holds [OperatorBounds] {C : PriceSystem ι} (p : PairedExpression X A)
    (x : Hall C (X.safe C.mood)) : Prop :=
  chord ((p.cable false).eval C) ((p.cable true).eval C) halfTime = x ⊠ p.spectator C

def tensor (p : PairedExpression X A) (q : PairedExpression Y B) :
    PairedExpression (X ◇ₛ Y) (A ◇ₛ B) where
  cable v := ((p.cable v).tensor (q.cable v)).perm fun _ => prodProdProdComm ..
  spectator C := p.spectator C ⊠ q.spectator C

def rename (e : ∀ i, X i ≃ Y i) (p : PairedExpression X A) : PairedExpression Y A where
  cable v := (p.cable v).perm fun i => prodCongr (e i) (Equiv.refl _)
  spectator C := p.spectator C

/-- Additional origin on active. -/
def addOrigin (Y : Reg ι) (p : PairedExpression X A) : PairedExpression (Y ◇ₛ X) A where
  cable v := ((Cable.O Y).tensor (p.cable v)).perm fun _ => (prodAssoc ..).symm
  spectator C := p.spectator C

def append (p : PairedExpression X A) (f : SideExpression B) : PairedExpression X (A ◇ₛ B) where
  cable v := ((p.cable v).tensor (f.cable v)).perm fun _ => prodAssoc ..
  spectator C := p.spectator C ⊠ f.spectator C

def prepend (f : SideExpression B) (p : PairedExpression X A) : PairedExpression X (B ◇ₛ A) where
  cable v := ((f.cable v).tensor (p.cable v)).perm fun _ =>
    (prodAssoc ..).symm.trans <|
      (prodCongr (prodComm ..) (Equiv.refl _)).trans (prodAssoc ..)
  spectator C := f.spectator C ⊠ p.spectator C

end PairedExpression

namespace SideExpression

def Holds [OperatorBounds] (C : PriceSystem ι) (f : SideExpression A) : Prop :=
  chord ((f.cable false).eval C) ((f.cable true).eval C) halfTime = f.spectator C

def tensor (f : SideExpression A) (g : SideExpression B) : SideExpression (A ◇ₛ B) where
  cable v := (f.cable v).tensor (g.cable v)
  spectator C := f.spectator C ⊠ g.spectator C

def origin (A : Reg ι) : SideExpression A where
  cable _ := .O A
  spectator C := hallO C _

end SideExpression

end OAI.NumberTheory.Transcendence.VolumeComparison
