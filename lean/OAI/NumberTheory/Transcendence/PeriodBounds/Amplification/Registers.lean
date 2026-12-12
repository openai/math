module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Radius

/-!
# Supplies of auxiliary registers

Summary `Buffet`, including choice of slot types.
Also a few results on amplifying with only a subset of the slots.

This doesn't tackle interpolation (for that, allow enlarging the
supply, see `Shallop`). At this layer we don't even have to be in
archimedean mode.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply

open OAI.NumberTheory.Transcendence.Schanuel Circuit ShiftedLattice CAT

variable {ι : Type}

section
variable [OperatorBounds] [Stabilize.{1,1}]
  (C : PriceSystem ι) {S : Mask (Safe C.mood)} (L : Nook C S)
  (I : L.D → Type 1) (A : Safe C.mood)

open Whole

/-- Amplifying with just a given set of slots (no infinitude
assumption on this set). Compare also the constructor with a
given set of trays in Pitch.Stock.span (PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficients). -/
def usage (s : Set (Sigma I)) : Set (Whole C L I A) :=
  closure {y | ∃ t : Tray L.reg I, t.box.Inside s ∧ ∃ a, place C L t a = y}

/-- The amplification with this subset of slots has these
properties in the bigger amplification. -/
structure Usage (s : Set (Sigma I)) : Prop where
  trays (t u : Tray L.reg I) (ht : t.box.Inside s) (hu : u.box.Inside s) :
    ∃ v : Tray L.reg I, v.box.Inside s ∧ t ≤ v ∧ u ≤ v
  closed : IsClosed (usage C L I A s)
  solo (x : Hall C A) : Whole.solo C L I x ∈ usage C L I A s
  place (t : Tray L.reg I) (h : t.box.Inside s) (x : Hall C (A ◇ t.reg)) :
    Whole.place C L t x ∈ usage C L I A s
  top (h : s = Set.univ) : usage C L I A s = Set.univ
  lattice {x y} (hx : x ∈ usage C L I A s) (hy : y ∈ usage C L I A s) :
    x ⊔ y ∈ usage C L I A s ∧ x ⊓ y ∈ usage C L I A s ∧
    (∀ r, shift x r ∈ usage C L I A s) ∧
    (∀ r, chord x y r ∈ usage C L I A s)
  enlarge {J} [∀ d, Infinite (J d)]
      (f : Rename I J) (t : Set (Sigma J))
      (h : Set.MapsTo (f.onSlots) s t) :
    Set.MapsTo ((table C L).move f) (usage C L I A s) (usage C L J A t)

/-- Pins for a sufficiently stocked supply (including the Usage of
any subset of slots and stabilization before centering).
No growth conditions here. -/
structure Enough : Prop extends Seating C L I A, Basic C L I A where
  smaller (s : Set (Sigma I)) : Usage C L I A s
  smaller_origin (s : Set (Sigma I)) : o C L I A ∈ usage C L I A s

end

section

variable [OperatorBounds] [Stabilize.{1,1}] (C : PriceSystem ι)

/-- Slot types and register assignment pinned by an equivalence
(handy in stating the choices). -/
structure Assigns {S} (L : Nook C S)
    {D : Type 1} (r : D → Safe C.mood) : Prop where
  slots : ∃ e : L.D ≃ D, L.reg = r ∘ e
  allowed (d : L.D) : L.Radius.ok (L.reg d)
  tray {I} (t : Tray L.reg I) : L.Radius.ok t.reg

variable [Evac]

structure InputBounds : Prop where
  c (u : Range) :
    Assigns C (Nook.bowl C u) (repertoire (poly C.mood u)) ∧
    (Nook.bowl C u).Broad ∧
    ∀ A, (Nook.bowl C u).Radius.ok A ↔ poly C.mood u A
  d [Digit] (u v w : Range) :
    Assigns C (Nook.store C u v w) (repertoire (stockroom C.mood u v w)) ∧
    (Nook.store C u v w).Broad

  /-- Can even just have the dimensions represented, up to
  eventual equality. -/
  custom_c {D : Type 1} (r : D → Safe C.mood) (u : Range)
    (allow : ∀ d, poly C.mood u (r d))
    (has : ∀ A, poly C.mood u A → Models r A) :
    ∃ L : Nook C (Mask.poly C.mood),
      Assigns C L r ∧ ∀ A, L.Radius.ok A → poly C.mood u A
  custom_d [Digit] {D : Type 1} (r : D → Safe C.mood) (u v w : Range)
    (allow : ∀ d, stockroom C.mood u v w (r d))
    (has : ∀ A, stockroom C.mood u v w A → Models r A) :
    ∃ L : Nook C (Mask.library C.mood), Assigns C L r

end

structure Buffet : Prop where
  deps : OperatorBounds ∧ Stabilize.{1,1} ∧ Evac
  more {D : Type 1} (I J : D → Type 1) :
    ∃ (K : D → Type 1) (f : Rename I K) (g : Rename J K),
      (∀ d, Uncountable (K d)) ∧ Separate f g
  menu {ι : Type} [OperatorBounds] [Stabilize.{1,1}] [Evac]
    (C : PriceSystem ι) : InputBounds C
  enough {ι : Type} [OperatorBounds] [Stabilize.{1,1}] (C : PriceSystem ι)
    {S : Mask (Safe C.mood)} (L : Nook C S)
    (I : L.D → Type 1) [∀ d, Infinite (I d)] (A : Safe C.mood) :
    Enough C L I A

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
