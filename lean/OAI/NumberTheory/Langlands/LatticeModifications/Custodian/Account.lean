module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Cash

/-!
# Account: ambient and pay wires in a positive word

An account quotes ambient coupon prices (`Epic.Crate`). It sends the
ambient wire to an ordinary wire. Fees are charged on the ordinary
wire by pulling back.

* `Account`: one year.
* `Register`: an epoch of years.
* `Fiscal`: currency criterion. Requires ambient `Epic.Crate.Special`
  on the kernel, and that the ordinary wire really is a quotient.
* `BlendAt`: product criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open scoped Ac

/-- Quote data, on ordinary wire X, in one year. -/
structure Account (g : Gear) (S : Type*) (X : g.N) where
  amb : g.N
  send : Mor amb X
  stall : Stall g S amb

namespace Account

variable {g : Gear} {S : Type*} {X : g.N} (p : Account g S X)

/-- Acting through a spectator wire. -/
def wr (F : g.N) : Account g S (X ⊗ₒ F) :=
  ⟨p.amb ⊗ₒ F, p.send ▷ₐ F, p.stall.wr F⟩

def pre (x : g.c.Cut X) : g.c.Cut p.amb :=
  (g.c.ev.map p.send).pull x

def post (u : g.c.Cut p.amb) : g.c.Cut X :=
  g.c.map p.send u

end Account

variable {I : Type}

abbrev Wire (g : I → Gear) := ∀ i, (g i).N

/-- Accounts over an epoch of years. -/
structure Register (U : UFrame I) (g : I → Gear) (S : Type*) (X : Wire g) where
  acct : ∀ i, Account (g i) S (X i)

namespace Register

variable {U : UFrame I} {g : I → Gear} {S : Type*} {X : Wire g} (p : Register U g S X)

def amb : Wire g := fun i => (p.acct i).amb

def send : ∀ i, Mor (p.amb i) (X i) := fun i => (p.acct i).send

def ker : Plate g p.amb := fun i => ((g i).c.ev.map (p.send i)).ker

def crate : Crate U g S p.amb := ⟨fun i => (p.acct i).stall⟩

def wr (F : Wire g) : Register U g S (fun i => X i ⊗ₒ F i) :=
  ⟨fun i => (p.acct i).wr (F i)⟩

def pre (E : Plate g X) : Plate g p.amb :=
  fun i => (p.acct i).pre (E i)

def post (E : Plate g p.amb) : Plate g X :=
  fun i => (p.acct i).post (E i)

/-- Currency criterion. -/
structure Fiscal (r : ℝ) : Prop where
  epi : ∀ᶠ i in U.f, ((g i).c.ev.map (p.send i)).Epic
  special : p.crate.Special p.ker r

def Pays (a : S → ℝ) (E : Plate g X) : Prop :=
  p.crate.Pays a (p.pre E)

def Full (a : S → ℝ) (E : Plate g X) : Prop :=
  p.crate.Full a (p.pre E)

def Cleared (warm : (S → ℝ) → Prop) (a : S → ℝ) (E : Plate g X) : Prop :=
  p.crate.Cleared warm a (p.pre E)

variable {T : Type*} {V : Type*} {Y Z : Wire g}

/-- Product criterion, via specified ambient product. -/
structure BlendAt (q : Register U g T Y) (r : Register U g V Z)
    (f : ∀ i, Mor (X i ⊗ₒ Y i) (Z i))
    (proto : ∀ i, Mor (p.amb i ⊗ₒ q.amb i) (r.amb i))
    (R : S → T → V → Prop) : Prop where
  square : ∀ᶠ i in U.f, proto i ≫ₐ r.send i = p.send i ⊗ₐ q.send i ≫ₐ f i
  blend : p.crate.BlendAt q.crate r.crate proto R

abbrev Blend (q : Register U g S Y) (r : Register U g S Z)
    (f : ∀ i, Mor (X i ⊗ₒ Y i) (Z i))
    (proto : ∀ i, Mor (p.amb i ⊗ₒ q.amb i) (r.amb i)) :=
  p.BlendAt q r f proto fun x y z => x = z ∧ y = z

end Register

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
