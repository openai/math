module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Printing
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pairing
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Stencil

/-!
# Yearbook

API for reading a booklet over an epoch. Each fee charges a panel on years by
the PIN recipe. Cost is era revenue. Use at any one token sequence; stations
needn't be discussed yet.

`Almanac`: left/right/joint slot apparatus. At a token sequence paying for
both slots and the joint projection (`Entry`), assume the product law: the
rectangular product of any two single fees charges their combined fee.
Thus a stencil requirement is charged also by a coupon built using unary
coupons, via slot pairing and pulling. `Print` hypothesis for being able to
do this on all plain pages of a station.

Separate files prove consequences and construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply Pillar
open scoped Ac Topology
open Slots Epic.Crate Register

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {X : Type*} {Y : Type*} {Z : Type*}
variable {U : UFrame I} {book : Books h.gears}

/-- Unit of account kept under control. -/
def Affordable (c d : Cash U) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in U.f, c.unit i ≤ K * d.unit i

abbrev Receipt (h : Holders p) (A : I → Tokens) :=
  h.Cuts (fun i => M.V i (A i))

namespace Booklet
variable (l : Booklet h book X)

/-- Cash of a word, by the page at its tag. -/
def coin (U : UFrame I) (A : I → Tokens) : Cash U where
  unit i := (l.page (A i).pay i).stall.width * (l.page (A i).pay i).stall.unit
  pos := .of_forall fun i => mul_pos
    (l.page (A i).pay i).stall.width_pos
    (l.page (A i).pay i).stall.unit_pos

variable (e : U.Epoch)

def panel (a : X → ℝ) : h.Panel :=
  l.pin e.inn (fun _ => a)

/-- Register at the tag. -/
abbrev reg (A : I → Tokens) (t : I) :=
  l.wallet (e.inn t) (A t).pay

def cost (A : I → Tokens) (a : X → ℝ) (t : I) : ℝ :=
  (l.reg e A t).crate.value a

def penalty (A : I → Tokens) (a b : X → ℝ) (t : I) : ℝ :=
  l.cost e A (a ⊔ b) t - l.cost e A a t

structure Uses (W : ℝ) (A : I → Tokens) : Prop where
  pos : 0 < W
  read : ∀ᶠ t in U.f, Reads book (e.inn t) A (A t).pay
  fiscal : ∀ᶠ t in U.f, ∃ x, (l.reg e A t).Fiscal x
  print : ∀ᶠ t in U.f, (l.reg e A t).Printable (holders h)
  width : ∀ᶠ t in U.f, ∀ᶠ i in (e.inn t).f,
    (l.page (A t).pay i).stall.width * W = (h i).width
  deep (k : ℝ) : 0 ≤ k → ∀ᶠ t in U.f, (l.reg e A t).crate.Deep k

/-- In each era the given receipt charges precisely this fee. -/
structure Charges (A : I → Tokens) (a : X → ℝ) (P : Receipt h A) : Prop where
  small : SmallFee a
  full : ∀ᶠ t in U.f, ∃ E, (l.reg e A t).Full a E ∧
    ∀ᶠ i in (e.inn t).f, Sync (h i).c.Cut (P i) (E i)

end Booklet

/-- Box around receipts. -/
def enclose {A B : I → Tokens} (C : I → Tokens)
    (P : Receipt h A) (Q : Receipt h B) : Receipt h C :=
  fun i => (h i).c.map ((M.book i).mul (A i) (B i) (C i)) ((h i).g.rect (P i) (Q i))

def Merges (book : Books h.gears) (e : U.Epoch) (A B C : I → Tokens) :=
  ∀ᶠ t in U.f, ReadsMul book (e.inn t) A B C (A t).pay (B t).pay (C t).pay

/-- Compatibility through all eras, with multiplication. -/
structure Cross (e : U.Epoch)
    (l : Booklet h book X) (m : Booklet h book Y) (n : Booklet h book Z)
    (R : X → Y → Z → Prop) (A B C : I → Tokens) : Prop where
  merges : Merges book e A B C
  blend : ∀ᶠ t in U.f, ∃ proto,
    (l.reg e A t).BlendAt (m.reg e B t) (n.reg e C t)
      (book.mul (A t).pay (B t).pay (C t).pay) proto R

/-- Three booklets, single width and slotted projections. -/
structure Almanac (h : Holders p) (book : Books h.gears)
    (X : Type*) (Y : Type*) (Z : Type*) where
  west : Booklet h book X
  east : Booklet h book Y
  joint : Booklet h book Z
  l : Z → X
  r : Z → Y
  S : Finset ℕ
  T : Finset ℕ
  W : ℝ

namespace Almanac

variable (v : Almanac h book X Y Z)

def swap : Almanac h book Y X Z :=
  ⟨v.east, v.west, v.joint, v.r, v.l, v.T, v.S, v.W⟩

/-- Usage with exact rectangular product rule. -/
structure Entry (e : U.Epoch) (A : I → Tokens) : Prop where
  west : v.west.Uses e v.W (words A v.S)
  east : v.east.Uses e v.W (words A v.T)
  joint : v.joint.Uses e v.W A
  product {a b} {P Q : h.Panel} :
    v.west.Charges e (words A v.S) a (P.on _) →
    v.east.Charges e (words A v.T) b (Q.on _) →
    v.joint.Charges e A (combined v.l v.r a b) ((h.pair v.S v.T P Q).on A)

/-- Also allowing comparison in selected units. -/
structure Loaded (e : U.Epoch) (A : I → Tokens) (c d f : Cash U) : Prop
    extends v.Entry e A where
  total : Affordable (v.joint.coin U A) c
  left : Affordable (v.west.coin U (words A v.S)) d
  right : Affordable (v.east.coin U (words A v.T)) f

variable (s : Station I)

abbrev AtMark (e : s.U.Epoch) (A : I → Tokens) (m : I → Marker) :=
  v.Loaded e A (h.cash s m) (h.cash (s.onSlots v.S) (markers m v.S))
    (h.cash (s.onSlots v.T) (markers m v.T))

structure Gross (e : s.U.Epoch) : Prop where
  usage : ∀ {x A m}, OrdMark s.wild x A m → v.AtMark s e A m

/-- Hypothesis for all plain pages. Need square only in west-east order;
usage in the other direction is automatic. -/
structure Print (D : Deck s.U) (c : I → Vacuum.RateCard) : Prop where
  press : Printing s D c book
  slots : Bisects s v.S v.T
  west : v.west.Imprint (s.onSlots v.S) D c v.W
  east : v.east.Imprint (s.onSlots v.T) D c v.W
  joint : v.joint.Imprint s D c v.W
  square : ∀ᶠ t in s.U.f, ∀ α β γ,
    payOK (s.onSlots v.S).F (D.tray t) α →
    payOK (s.onSlots v.T).F (D.tray t) β →
    payOK s.F (D.tray t) γ →
    CatWords α β γ →
    let V := D.epoch.inn t
    (v.west.wallet V α).Square (v.east.wallet V β) (v.joint.wallet V γ)
      (book.mul α β γ) v.l v.r

end Almanac

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
