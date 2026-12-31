module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.DustCost

/-!
# Needlework: mills with a selector on each grain

Part of the literal-dust construction for Paper 5.
A particle has two emissions. For some particles the first input slot
is bigger than we need; we require it to lie in the selected channel.
Thus **(first restricted, second full)** packages the actual inputs.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust

variable {α : Type} {K : Ac.{0}} [Tensor K]

/-- A pair emitter with designated *selector* on the carrier. -/
structure Pin (Y : K) where
  carrier : K
  emit : Mor carrier (bip Y Y ⊗ₒ carrier)
  e : Mor carrier carrier

namespace Pin

variable {Y : K}

def left (x : Pin Y) : Mor x.carrier (Y ⊗ₒ x.carrier) :=
  x.emit ≫ₐ bip.fst ▷ₐ _

def right (x : Pin Y) : Mor x.carrier (Y ⊗ₒ x.carrier) :=
  x.emit ≫ₐ bip.snd ▷ₐ _

structure Sharp (x : Pin Y) : Prop where
  stay : x.e ≫ₐ x.left = x.left ≫ₐ Y ◁ₐ x.e
  hit : x.right ≫ₐ Y ◁ₐ x.e = x.right

structure Moves (x y : Pin Y) (f : Mor x.carrier y.carrier) : Prop where
  emit : RotorSet.Carries f x.emit y.emit
  e : x.e ≫ₐ f = f ≫ₐ y.e

def pad (x : Pin Y) (D : K) : Pin Y :=
  ⟨x.carrier ⊗ₒ D, RotorSet.pad x.emit D, x.e ▷ₐ D⟩

/-- Extension by a spectator of rank one + change of coordinates. -/
def Reaches (r : K → ℝ) (x y : Pin Y) : Prop :=
  ∃ (D : K) (e : IsoA (x.carrier ⊗ₒ D) y.carrier), r D = 1 ∧ Moves (x.pad D) y e.hom

instance : Inhabited (Pin Y) := ⟨⟨tUnit K,0,0⟩⟩

end Pin

/-- Selector array. -/
structure Key (m : Mill K α) where
  e (H : Finset (Finset α)) (j : Finset α) : Mor (m.car H) (m.car H)

variable {m : Mill K α}

namespace Key

/-- Grain pin in a packet. -/
def pin (k : Key m) (H : Finset (Finset α)) (j : Finset α) : Pin (m.b.v j) :=
  ⟨_,m.r.turn H j,k.e H j⟩

/-- Project a column term at j onto the selected channel. -/
def select (k : Key m) (A : Finset α) (H : Finset (Finset α)) (j : Finset α) :
    Mor (m.term A H) (m.term A H) :=
  m.b.v A ◁ₐ k.e H j

variable [DecidableEq α]

structure Good (k : Key m) (B : Finset α) : Prop where
  sharp {H j} : H ⊆ B.powerset → j ∈ H → (k.pin H j).Sharp
  move {H D E j} : CatWords H D E → E ⊆ B.powerset → j ∈ H →
    Pin.Moves ((k.pin H j).pad (m.car D)) (k.pin E j) (m.r.book.mul H D E)

/-- Constraint equation: at each edge, the lower input slot contains no dummies. -/
def watch (k : Key m) (c : Cell α) (a : Pair c.G) :
    Mor (m.cell c).col (m.term c.A c.G) :=
  bipro.proj _ a.lo ≫ₐ (aid _ - k.select c.A c.G a.j)

abbrev extra (m : Mill K α) (c : Cell α) :=
  bipro fun _ : Pair c.G => m.term c.A c.G

/-- Constrained binary differential (map to constraint and row outputs). -/
def test (k : Key m) (c : Cell α) :
    Mor (m.cell c).col (bip (m.cell c).row (extra m c)) :=
  bip.lift (m.cell c).d (bipro.lift (watch k c))

end Key

variable [DecidableEq α]

/-- Strict kernel sections. -/
structure Strict (w : Weave K α) (k : Key w.toMill) (B : Finset α) : Prop where
  good : k.Good B
  valid : w.Valid B
  solves {c : Cell α} : c.Fits B → w.inc c ≫ₐ k.test c = 0
  factor {c : Cell α} : c.Fits B → ∀ {X} (f : Mor X (w.cell c).col),
    f ≫ₐ k.test c = 0 → f ≫ₐ w.retract c ≫ₐ w.inc c = f

/-- Fee error estimate relative to unconstrained differential. -/
def HasSlack (w : Weave K α) (p : Supply.Cost K) (B : Finset α) : Prop :=
  ∀ {c : Cell α}, c.Fits B →
    (w.cell c).null p ≤ p.rank (w.v c) + ∑ a : Pair c.G, p.loss ((w.cell c).leg a false)

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
