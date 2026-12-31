module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Console

/-!
# Signal quality interface

Accuracy and finite color budgets. The latter capture the span/list
phenomenon: if two tags have identical differences *within* colors,
they predict each other at list entropy at most the log color count.

`Music` asserts existence of consoles meeting these budgets for all bounded
algebraic commands, including at the sharper precision for short row kicks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch Filter Real
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} {U : UFrame I}

inductive Channel
  | sharp
  | broad

namespace Channel

def near (c : Channel) : ℕ := match c with | sharp => 2 | broad => 92
def cost (c : Channel) (s : Scale) := match c with
  | sharp => s.M ^ 4
  | broad => s.M ^ 94

def budget (c : Channel) (s : Scale) := exp (s.M ^ c.near)

end Channel

def Few {X A : Type} (b : ℝ) (f : X → A) : Prop :=
  ∃ (C : Type) (_ : Finite C) (mark : X → C), log (Nat.card C) ≤ b ∧
    ∀ x y, mark x = mark y → f x = f y

def Copies {X A B : Type} (b : ℝ) (f : X → A) (g : X → B) : Prop :=
  ∃ (C : Type) (_ : Finite C) (mark : X → C), log (Nat.card C) ≤ b ∧
    ∀ x y, mark x = mark y → (f x = f y ↔ g x = g y)


def Audible (s : Scale) {J : Type} (b : J → ℝ) : Prop :=
  ∀ j, |b j| ≤ exp (s.M^83)

/-- Encoder accuracy at a pixel, actual value `a`, encoded value `b`. -/
structure Tunes (s : Scale) {J : Type} (a b : J → ℝ) : Prop where
  actual : Audible s a
  encoded : Audible s b
  error (j) : |b j - a j| ≤ exp (-(s.M^110))

namespace Modem

variable (m : Modem E) (s : Scale)

abbrev Note := Fin m.d → ℝ

structure Paid (v : ℝ) (x : m.θ.Local) : Prop where
  paid : m.θ.Paid x v
  real : |m.θ.real x| ≤ v

def Tuned (s : Scale) (c : Channel) (x : m.θ.Local) : Prop :=
  m.Paid (c.budget s ^ 2) x

variable {J : Type} [Fintype J]

def Rhyme (s : Scale) (c : Channel) (x : J → m.θ.Local)
    (α : m.Note) (β : J → m.Note) : Prop :=
  (∀ j, m.Tuned s c (x j)) ∧
  ∃ (α' : m.Note) (β' : J → m.Note), Tunes s α' α ∧ (∀ j, Tunes s (β' j) (β j)) ∧
    α' = ∑ j, m.θ.real (x j) • β' j

def Clap (s : Scale) (x : m.θ.Local) (α β : m.Note) : Prop :=
  ∃ α' β', Tunes s α' α ∧ Tunes s β' β ∧ α' ⬝ᵥ β' = m.θ.real x


abbrev Circle := ZMod (m.band s)

def woundRow (α : m.Note) (y : m.Hidden s) : m.Circle s := ⌊α ⬝ᵥ digits y⌋
def woundCol (β : m.Note) (j : m.Circle s) : m.Hidden s :=
  fun l => ⌊j.val * β l⌋

abbrev Couple := Equiv.Perm (m.Mark s × m.Circle s)

open Channel _root_.NumberField
open scoped BigOperators

structure Coupled (k : m.Console s) (w : m.Couple s) : Prop where
  row (α : m.Note) (h : Audible s α) :
    Copies (broad.cost s)
      (fun t : (m.Mark s × m.Circle s) × m.Hidden s => t.1.1 + k.row α t.2)
      (fun t => (w t.1).2 + m.woundRow s α t.2)
  col (β : m.Note) (h : Audible s β) :
    Few (broad.cost s) (fun t => k.col β t.1 - m.woundCol s β (w t).2)

structure Live (k : m.Console s) : Prop where
  valid : m.Valid s k
  couple : ∃ w, m.Coupled s k w
  cross (x : m.θ.Local) (hx : m.Tuned s .broad x)
      (α β : m.Note) (h : m.Clap s x α β) :
    Few (broad.cost s) (fun t : m.Hidden s × m.Mark s =>
      k.row α (t.1 + k.col β t.2) - (k.row α t.1 + m.lift s x * t.2))
  press (x : 𝓞 E) (hx : m.θ.r.Small x (exp (s.M^83)))
      (α β : m.Note) (h : m.Clap s (m.θ.int x) α β) (z : m.Mark s) :
    (𝔼 y, failure (k.row α (y + k.col β z) =
      k.row α y + m.lift s (m.θ.int x) * z)) ≤ exp (-(s.M^82))

structure Chorus (J : Type) [Fintype J] (k : m.Console s) : Prop where
  row {c} {x : J → m.θ.Local} {α : m.Note} {β : J → m.Note}
    (h : m.Rhyme s c x α β) :
    Few (c.cost s) (fun y => k.row α y - ∑ j, m.lift s (x j) * k.row (β j) y)
  col {x : J → m.θ.Local} {α : m.Note} {β : J → m.Note}
    (h : m.Rhyme s .broad x α β) :
    Few (broad.cost s) (fun z => k.col α z - ∑ j, k.col (β j) (m.lift s (x j) * z))

end Modem

class Music : Prop where
  play {E : Type} [Field E] [NumberField E] (m : Modem E)
      {I : Type} {U : UFrame I} (s : Frame U) :
    ∃ k : m.Fleet s,
      (∀ᶠ i in U.f, m.Live (s i) (k i)) ∧
      (∀ (J : Type) [Fintype J], ∀ᶠ i in U.f, m.Chorus (s i) J (k i))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
