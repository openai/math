module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wreath
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeBoard

/-!
# Pressing mixers

`Pressed` mixers, a strengthening of `Mixer.Runs` and `Twisted`. Assembled by
concrete syntax from the underlying sparks. Can be matched along a Lens
by extending matches on sparks.

Only needed for some old-side payment criteria. Others can use
`Mixer.Runs` and the coarser `Twisted` on each axis separately.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Mirror
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {α : Type}

namespace Stamping

variable (r : Graded N Grade)

abbrev Turns (B : α → Tokens) := Mixer (fun j => r.v (deg (B j)))

def still (C : N) : Mor C (r.v (deg ∅) ⊗ₒ C) :=
  (tLUnit _).inv ≫ₐ r.book.unit ▷ₐ C

/-- Mixer with nothing in it yet. -/
def idle : Turns r (fun _ : α => ∅) :=
  ⟨_, fun _ => still r (tUnit N)⟩

/-- Assignment of a chip to at most one axis. -/
abbrev Aim (α : Type) := α → Bool

def clear (s : Aim α) :=
  ∀ i j, i ≠ j → s i = false ∨ s j = false

def inc (s : Aim α) (j : α) := (s j).toNat

variable {r} {A : Tokens}

def pay (A : Tokens) : Bool → Tokens
  | true => A
  | false => ∅

def arrow (v : r.Mover A) :
    (b : Bool) → Mor v.carrier (r.v (deg (pay A b)) ⊗ₒ v.carrier)
  | true => v.val
  | false => still r v.carrier

def jewel (v : r.Mover A) (s : Aim α) : Turns r (fun j => pay A (s j)) :=
  ⟨v.carrier, fun j => arrow v (s j)⟩

def wrap {X Y : N} {B : Tokens} (f : Mor X (r.v (deg B) ⊗ₒ X)) (g : Mor Y (r.v (deg A) ⊗ₒ Y))
    (D : Tokens) : Mor (X ⊗ₒ Y) (r.v (deg D) ⊗ₒ (X ⊗ₒ Y)) :=
  f ⊗ₐ g ≫ₐ Palet.swim (r.book.mul B A D) _ _

def add {B : α → Tokens} (x : Turns r B) (v : r.Mover A) (s : Aim α)
    (D : α → Tokens) : Turns r D :=
  ⟨x.C ⊗ₒ v.carrier, fun j => wrap (x.send j) (arrow v (s j)) (D j)⟩

abbrev Ticket (r : Graded N Grade) (α : Type) := Aim α → ButtonPass r

end Stamping
open Stamping

variable {r : Graded N Grade}

/-- Mixer stamped from sparks. -/
inductive Pressed (p : Stamping.Ticket r α) : (α → ℕ) → {B : α → Tokens} → Turns r B → Prop
  | idle : Pressed p 0 (Stamping.idle r)
  | jewel {A v s} :
    clear s → p s A v → Pressed p (inc s) (jewel v s)
  | add {B} {x : Turns r B} {m A v s D} :
    Pressed p m x →
    clear s → p s A v → (∀ j, CatWords (B j) (pay A (s j)) (D j)) →
    Pressed p (m + inc s) (add x v s D)

theorem Pressed.mono {p q : Stamping.Ticket r α} {m B} {x : Turns r B} (h : Pressed p m x)
    (le : ∀ s A v, p s A v → q s A v) : Pressed q m x := by
  induction h with
  | idle => exact .idle
  | jewel u h => exact .jewel u (le _ _ _ h)
  | add _ u h cat ih => exact .add ih u (le _ _ _ h) cat

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
