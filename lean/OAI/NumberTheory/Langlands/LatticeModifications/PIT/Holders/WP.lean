module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holder
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Cash.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Panels

Positive station exhibition for ordinary tests. Here a coupon plate lives in
an observed gadget before display to the lamp; one can check peeling (or
detection) in gear costs and then display. See `Weed.lean`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply Pillar
open scoped Ac

variable {I : Type} {M : Machine I}

/-- A holder year by year. -/
def Holders (p : Lamps M) := ∀ i, Holder (p i)

namespace Holders

variable {p : Lamps M} (h : Holders p)

abbrev gears (i) := (h i).gear

def Valid (U : UFrame I) := ∀ᶠ i in U.f, (h i).Valid

/-- The gear window is very long in width units. -/
def Deep (U : UFrame I) : Prop :=
  ∀ b : ℝ, ∀ᶠ i in U.f, (h i).width * b ≤ (h i).g.W

/-- Panel of actual cuts. -/
def Panel := ∀ i A, (h i).c.Cut (M.V i A)

/-- Cash of an ordinary test at a marker. -/
def cash (s : Station I) (m : I → Marker) : Cash s.U where
  unit i := (h i).width * s.unit m i
  pos := .of_forall fun i => mul_pos (h i).pos (Scale.unit_pos ..)

theorem cash_unit (s : Station I) (m : I → Marker) (i) :
    (h.cash s m).unit i = (h i).width * s.unit m i := rfl

/-- Raw world wires: Batteries, and cuts on a battery. -/
abbrev Cuts (E : Battery M) := ∀ i, (h i).c.Cut (E i)

def line (b : ℝ) (E : Battery M) : h.Cuts E :=
  fun i => Depths.D ((h i).width * b) _

def push (b : ℝ) {E : Battery M} (A : h.Cuts E) : h.Cuts E :=
  fun i => (tau ((h i).width * b) _).push (A i)

def pull (b : ℝ) {E : Battery M} (A : h.Cuts E) : h.Cuts E :=
  fun i => (tau ((h i).width * b) _).pull (A i)

variable {h}

abbrev Panel.cut (P : h.Panel) (i : I) (A : Tokens) := P i A

def Panel.wr (P : h.Panel) (i) (A : Tokens) (X : M.N i) :=
  (h i).c.wr (P.cut i A) X

def Panel.screen (P : h.Panel) : Plate p :=
  fun i A => (h i).showCut (P.cut i A)

/-- Mark-context evaluation. -/
def Panel.on (P : h.Panel) (A : I → Tokens) : h.Cuts (fun i => M.V i (A i)) :=
  fun i => P.cut i (A i)

def Panel.withWr (P : h.Panel) (A : I → Tokens) (E : Battery M) :
    h.Cuts (fun i => M.V i (A i) ⊗ₒ E i) :=
  fun i => P.wr i (A i) (E i)

instance : Top h.Panel := ⟨fun _ _ => ⊤⟩
instance : Bot h.Panel := ⟨fun _ _ => ⊥⟩
instance : Max h.Panel := ⟨fun P Q i A => P.cut i A ⊔ Q.cut i A⟩
instance : Min h.Panel := ⟨fun P Q i A => P.cut i A ⊓ Q.cut i A⟩

def Panel.Sal (U : UFrame I) (P : h.Panel) :=
  ∀ᶠ i in U.f, ∀ A, (h i).sal (P.cut i A)

/-- Admissible panels. -/
abbrev Lot (h : Holders p) (U : UFrame I) := {P : h.Panel // P.Sal U}

variable (h)

set_option backward.isDefEq.respectTransparency.types false in
/-- Limit order at marked ordinary words of a given width. -/
def Below (s : Station I) (x : Qty) (P Q : h.Panel) : Prop :=
  ∀ A m, OrdMark s x A m → (h.cash s m).Light (P.on A) (Q.on A)

/-- At most ε cost of inclusion defect. -/
def UpTo (s : Station I) (x : Qty) (P Q : h.Panel) (ε : ℝ) : Prop :=
  ∀ A m, OrdMark s x A m → ∀ᶠ i in s.U.f,
    gap (P.cut i (A i)) (Q.cut i (A i)) / (h.cash s m).unit i ≤ ε

set_option backward.isDefEq.respectTransparency.types false in
/-- Contains a whole slice in cash asymptotics. -/
def Thick {U : UFrame I} (c : Cash U) {X : Battery M} (A : h.Cuts X) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ c.Light (h.line b X) A

/-- Panel is thick on each mark. -/
def Dense (s : Station I) (x : Qty) (P : h.Panel) : Prop :=
  ∀ A m, OrdMark s x A m → h.Thick (h.cash s m) (P.on A)

set_option backward.isDefEq.respectTransparency.types false in
/-- Strong pullback under finitely many operations to the source simultaneously.
The strong version (uniformly quantified over all fixed translates) is stable
under adjacent slot coupon rectangles. -/
structure Detects {U : UFrame I} (c : Cash U) {J : Type*} [Fintype J] {X : Battery M}
    (Y : J → Battery M) (a : h.Cuts X)
    (f : ∀ j i, Mor (X i) (Y j i)) (b : ∀ j, h.Cuts (Y j)) : Prop where
  thick : h.Thick c a
  targets (j) : h.Thick c (b j)
  pull (t : ℝ) (ht : 0 ≤ t) : c.Light
    (fun i => Finset.univ.inf fun j => (h i).c.comap (f j i) (h.push t (b j) i))
    (h.push t a)

end Holders

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
