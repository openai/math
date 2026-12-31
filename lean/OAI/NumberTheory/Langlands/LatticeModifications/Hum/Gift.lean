module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Voice
public import Mathlib.Data.Fintype.BigOperators

/-!
# Gift pressure

The raw conclusion of the banded probe lemma. Works in an era (ultrafiltration
of actual gadgets). A `Gift` is a powered Hall price inequality, on a set of
composable pairs, i.e. with common output. In practice:
* single split, fast context, late parameter;
* many splits, slow context, fast parameter.

Only uses two reference levels (the "sleeve") per limb; on the parameter,
the base can be taken as the kernel of restriction to low-paid jets. All
prices are limits. To get eventual bounds on all choices, take offending
selections as the batteries/cuts here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

variable {I J : Type*} {g : I → Gear}

/-- Window for raw gifted tests. -/
structure Sleeve (X : Wire g) where
  /-- Yearly meter. -/
  m : I → ℝ
  cap : Cut X
  base : Cut X

variable {X : Wire g}

def Sleeve.carryBy (x : Sleeve X) (D : Wire g) : Sleeve (pair X D) :=
  ⟨x.m, carry x.cap D, carry x.base D⟩

def Sleeve.within (x : Sleeve X) (U : UFrame I) (p : Cut X) : Prop :=
  edge U x.m p x.cap = 0

def Sleeve.deficit (x : Sleeve X) (U : UFrame I) (p : Cut X) : ℝ≥0∞ :=
  edge U x.m x.cap (p ⊔ x.base)

def Sleeve.take (x : Sleeve X) (U : UFrame I) (p : Cut X) : ℝ≥0∞ :=
  edge U x.m p x.base

def coins [Fintype J] (a : J → ℝ≥0∞) : ℝ≥0∞ := (∑ j, a j) / Fintype.card J


variable (U : UFrame I) [Fintype J] {X Y : J → Wire g} {Z : Wire g}
  (f : ∀ j, Pair (X j) (Y j) Z)
  (x : ∀ j, Sleeve (X j)) (y : ∀ j, Sleeve (Y j)) (z : Sleeve Z)

/-- Gift test with no further spectators. -/
def GiftCore (thresh loss : ℝ≥0∞) : Prop :=
  ∀ (p : ∀ j, Cut (X j)) (q : ∀ j, Cut (Y j)) (r : Cut Z),
    (∀ j, Lead U (f j) (p j) (q j) r) →
    (∀ j, (x j).within U (p j)) → (∀ j, (y j).within U (q j)) →
    (∀ j, (y j).deficit U (q j) ≤ thresh) →
    coins (fun j => (x j).take U (p j)) ≤ z.take U r + loss

/-- Powered gift. -/
def Gift (thresh loss : ℝ≥0∞) : Prop :=
  ∀ (D E : Wire g), Light D → Light E →
    GiftCore U (fun j => power (f j) D E) (fun j => (x j).carryBy D)
      (fun j => (y j).carryBy E) (z.carryBy (pair D E)) thresh loss

end OAI.NumberTheory.Langlands.LatticeModifications.Hum
