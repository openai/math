module

public import OAI.ArithmeticGeometry.Langlands.Pack.Pad
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
public import OAI.NumberTheory.Langlands.PortPiece
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Circle
public import OAI.NumberTheory.Langlands.FinLaw.Uniform

/-! Passive readings for Pad sweeps.
Label = core with wrapped word port (low) and measured phases (high),
plus independent rounding jitter and row mask. Low heat cools the unread
suffix. High heat reads dithered digits of the phases translated by mask.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil

open ArithmeticGeometry.Langlands.Pack Real
open scoped Fin.CommRing


variable {K : Type} (a : Pad K)

def span := ⌈exp a.depth⌉₊

instance : NeZero (span a) := ⟨by unfold span; positivity⟩

abbrev Seed : Alphabet := Lab.ofFinite (Fin (span a))

def temp := 1 / √a.size

variable [NeZero a.radix]

abbrev Row : Alphabet := Lab.ofFinite a.Row

abbrev Word : Alphabet := Lab.ofFinite a.Word

abbrev Extra := (Seed a).prod (Row a)

abbrev Label (Core : Alphabet) := Core.prod (Extra a)

abbrev Phase (Core : Alphabet) := Core → Fin a.digits → UnitAddCircle

/-- Offset within a digit cell. -/
def offset (t : Seed a) : UnitAddCircle :=
  ((t.val : ℝ) / (span a * a.radix) : ℝ)

def digit (x : UnitAddCircle) (t : Seed a) : Fin a.radix :=
  (ZMod.finEquiv a.radix).symm (Parcel.cell a.radix (x + offset a t))

variable {Core : Alphabet} {a}

def digits (f : Phase a Core) (x : Core) (t : Seed a) : a.Row :=
  fun j => digit a (f x j) t

def send (f : Phase a Core) : Port (Row a) (Label a Core) where
  get x := x.2.2 + digits f x.1 x.2.1
  put x y := (x.1, x.2.1, y - digits f x.1 x.2.1)
  get_put _ _ := sub_add_cancel ..
  put_get _ := by rw [add_sub_cancel_right]; rfl
  put_put _ _ _ := rfl

variable (a)

abbrev Select (P : Fin a.layers → Prop) : Alphabet :=
  Lab.ofFinite (Subtype P → a.Row)

def select (P : Fin a.layers → Prop) [DecidablePred P] :
    Port (Select a P) (Word a) where
  get x i := x i.val
  put x y i := if h : P i then y ⟨i,h⟩ else x i
  get_put _ _ := funext fun i => dite_eq_left i.property
  put_get _ := funext fun i => by split <;> rfl
  put_put _ _ _ := funext fun i => by split <;> simp_all

abbrev tail (k : ℕ) := select a (fun i => k ≤ i.val)

abbrev head (k : ℕ) := select a (fun i => i.val < k)

variable {a} {S : Static}

abbrev all (v : Port (Word a) Core) : Port (Word a) (Label a Core) :=
  v.trans (.left ..)

def low (C : Climate S) (v : Port (Word a) Core) (k : ℕ) :=
  C.tag ((tail a k).trans (all v)) (-temp a)

def high (C : Climate S) (f : Phase a Core) :=
  C.tag (send f) (temp a)

variable [NormedField K]

def Forwards (v : Port (Word a) Core) (f : Phase a Core)
    (base : PhaseBase K) (s : K) (t : Fin a.digits → K) : Prop :=
  ∃ bad : Set Core, (FinLaw.unif Core).prob bad ≤ exp (-a.margin/2) ∧
    ∀ x ∉ bad, ∀ y ∉ bad, v.Orbit x y → ∀ j,
      dist (f x j - f y j) (base (t j * (s * (a.shift (v.get x) - a.shift (v.get y))))) ≤
        exp (-(a.g + a.margin/2))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil
