module

public import OAI.NumberTheory.Langlands.Cube.Geometry
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi

/-!
# Positive cube pairing: geometric input API

A `Tile` lists the prices to be processed for a cube. `Pairable` is
the **pure geometry** hypothesis for the KS estimate. It says
the geometry admits the perturbation-and-tie argument of `heights`.
The API applies also to joint and unary increments on peak coupons, to
line comparison slabs (truncated complex and masks), and to disjoint
comparison squares.

Orientation: fees = positive costs, section prices shrink.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

open Cube

universe u

/-- Shift a fee by a constant. -/
def addC {S : Type*} (a : S → ℝ) (r : ℝ) := fun s => a s + r

/-- Geometry of positive cube pairing. Commitments are the thick shelf,
regular strips, and link-action laws below. -/
structure Yard where
  /-- Site for heights -/
  S : Type u
  /-- Shape, e.g. width and aperture -/
  Shape : Type
  /-- Gross rate on paid strips -/
  gross : Shape → ℝ
  /-- Tick: price shelf exists -/
  tick : Shape → (S → ℝ) → Prop
  /-- Regular strip: at height and width, size is width times gross.
    Promise applies when both endpoint fees tick. -/
  strip : Shape → (S → ℝ) → ℝ → Prop
  /-- Tail pledge `z a W F r`. Height `a`, width `W`, selector `F`.
    For sufficiently small `h=W/m`, any integer translate in that strip,
    the price raised by `h • F` ticks; loss / h ≤ r + ε. -/
  tail : Shape → (S → ℝ) → ℝ → (S → ℝ) → ℝ → Prop
  /-- Horizontal increment label -/
  Note : Type u
  /-- Can perturb to this *raised* increment -/
  up : Note → Note → Prop
  /-- `leap e z z' δ`: the horizontal edge moves by `δ` in fees.
    At any ticks with this difference it pays, and on strips acts monically. -/
  leap : Note → Shape → Shape → (S → ℝ) → Prop

namespace Yard

variable (Y : Yard.{u})

abbrev Fee := Y.S → ℝ

/-- Regular endpoints of a strip -/
structure Paid (z : Y.Shape) (a : Y.Fee) (w : ℝ) : Prop where
  tick : Y.tick z a
  tick' : Y.tick z (addC a w)
  strip : Y.strip z a w

/-- All substrips regular -/
def Room (z : Y.Shape) (a : Y.Fee) (W : ℝ) : Prop :=
  ∀ r w : ℝ, 0 ≤ r → 0 < w → r + w ≤ W → Y.Paid z (addC a r) w

/-- Comparing two axes, possibly static. -/
def Higher : Option Y.Note → Option Y.Note → Prop
  | some x, some y => Y.up x y
  | none, none => True
  | _, _ => False

/-- Absence of Note means static, i.e. comparison via identity.
  Direction of price change is **down**. -/
def Link (z z' : Y.Shape) (a b : Y.Fee) : Option Y.Note → Prop
  | none => z = z' ∧ b ≤ a
  | some e => Y.leap e z z' (b-a)

end Yard

/-- Geometry of a cube.
Layers strictly below `lo` are ignored.
For slab cone use one extra static axis and `lo = 2`;
this certifies KS at layers ≥3. -/
structure Tile (Y : Yard.{u}) (n : ℕ) where
  W : ℝ
  lo : ℕ
  z : Vtx n → Y.Shape
  a : Vtx n → Y.Fee
  axis : Fin n → Option Y.Note

namespace Tile
variable {Y : Yard.{u}} {n : ℕ} (T : Tile Y n)

def Has (s : Vtx n) : Prop := T.lo ≤ level s

def At (k : ℕ) : Prop := T.lo ≤ k - 1

structure Coherent : Prop where
  width : 0 < T.W
  room : ∀ s, T.Has s → Y.Room (T.z s) (T.a s) T.W
  step : ∀ {s t j}, Step s t j → T.Has s →
    Y.Link (T.z s) (T.z t) (T.a s) (T.a t) (T.axis j)

/-- `ε`-selectors. Row `j` will use direction `j` to contract. -/
structure Tie (F : Fin n → Y.Fee) (r : Vtx n → Fin n → ℝ) (ε : ℝ) : Prop where
  range : ∀ j s, 0 ≤ F j s ∧ F j s ≤ 1
  cover : ∀ s, ∃ j, F j s = 1
  pledge : ∀ s, T.Has s → ∀ j, Y.tail (T.z s) (T.a s) T.W (F j) (r s j)
  mass : ∀ s, T.Has s → ∑ j, r s j ≤ Y.gross (T.z s) + ε
  balance : ∀ {s t j}, Step s t j → T.Has s → r t j ≤ r s j + ε
  /-- On static edges: equal price where selector moves -/
  equal : ∀ {s t j}, Step s t j → T.Has s → T.axis j = none →
    ∀ x, F j x ≠ 0 → T.a s x = T.a t x

def update (b : Vtx n → Y.Fee) (ax : Fin n → Option Y.Note) :=
  { T with a := b, axis := ax }

/-- The root tile is regular and admits the tie argument after
arbitrarily small perturbations. -/
structure Pairable : Prop extends T.Coherent where
  axes : 0 < n
  perturb : ∀ ε : ℝ, 0 < ε →
    ∃ b ax,
    (T.update b ax).Coherent ∧
    (∀ s, T.Has s → T.a s ≤ b s ∧ b s ≤ addC (T.a s) ε) ∧
    (∀ j, Y.Higher (T.axis j) (ax j)) ∧
    ∃ F r, (T.update b ax).Tie F r ε

end Tile
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
