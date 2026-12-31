module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Tag
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Two bumps squeezing prices
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open Cube
open scoped Ac

open Tag
variable {C : Ac} {Z : Type*}

/-- A yardstick attached to an observation at the bottom.
Center z and reserve d. -/
structure Belt (V : Tag C Z) where
  rail : ℚ → Tag C Z
  down : ∀ s t, Move (rail s) (rail t)
  pin : Pin (rail 0) V
  r : ℚ → ℝ
  z : ℚ
  d : ℚ

namespace Belt
variable {V : Tag C Z} (b : Belt V)

def hit (s : ℚ) : Move (b.rail s) V := (b.down s 0).seq b.pin.hom

abbrev x := b.z + b.d
abbrev y := b.z + 2*b.d
abbrev tap := b.hit b.x
abbrev slide := b.down b.y b.x

variable [Abel C] (L : Length C ℝ)

structure Tight : Prop where
  knit : Knit L (X := fun s => (b.rail s).x) (fun s t => (b.down s t).x) b.d b.z b.r
  joint {u} : Room b.d b.z u → (b.rail u).Joint
  paid {u t} : Room b.d b.z u → 0 ≤ t → t ≤ u → (b.down u t).Paid
  pinned : b.pin.hom.Paid

structure Clamped (S : Share V) (u : ℝ) : Prop where
  holds : Clasp (X := fun s => (b.rail s).v) (fun s t => (b.down s t).v)
    b.pin.v b.d b.z S.v
  cost : L.sb S.v ≤ L.sb b.tap.v.range + u

structure Filled (S : Share V) (u : ℝ) : Prop extends b.Tight L, b.Clamped L S u where
  spans : S.Spans
  quiet : Quiet b.d b.z b.r u

variable {b L}

namespace Tight

variable (t : b.Tight L)
include t

lemma room_x : Room b.d b.z b.x :=
  ⟨add_nonneg t.knit.nn t.knit.pos.le,
    add_le_add le_rfl (by linarith [t.knit.pos])⟩

lemma room_y : Room b.d b.z b.y :=
  ⟨add_nonneg t.knit.nn (by linarith [t.knit.pos]), le_rfl⟩

lemma hit {s : ℚ} (r : Room b.d b.z s) : (b.hit s).Paid :=
  (t.paid r le_rfl r.1).seq t.pinned

lemma tap : b.tap.Paid := t.hit t.room_x

lemma slide : b.slide.Paid :=
  t.paid t.room_y t.room_x.1 t.room_x.2

end Tight

lemma Filled.purse {S : Share V} {u : ℝ} (f : b.Filled L S u) :
    Purse L S.x b.tap.x b.slide.x (b.r b.z) u := by
  apply f.knit.purse (i := b.pin.x) _ f.quiet
  refine ⟨f.spans.lower (f.joint f.room_x) f.tap f.holds.in_, ?_⟩
  intro h
  have r : Room b.d b.z (b.z-b.d) := by
    constructor <;> linarith [f.knit.pos]
  exact f.spans.upper (f.hit r) (f.holds.out_ h)

/-- Crossing between belts: it suffices that a tap lands in a tap. -/
lemma carrier {S S' : Share V} {b' : Belt V} {u : ℝ}
    (f : b.Filled L S u) (f' : b'.Filled L S' u)
    (k : b.tap.x.range ≤ b'.tap.x.range) :
    L (S.x.defect S'.x) ≤ 2*u := by
  simpa using f.purse.spill_of_push (aid _) S'.x (by simpa using k.trans f'.purse.covers)

/-- Alternate crossing using the deeper tap. -/
lemma carrier_y {S S' : Share V} {b' : Belt V} {u : ℝ}
    (f : b.Filled L S u) (f' : b'.Filled L S' u)
    (k : (b.hit b.y).x.range ≤ b'.tap.x.range) :
    L (S.x.defect S'.x) ≤ 2*u := by
  suffices L (((aid _).push S.x).defect S'.x) ≤ 2*u by simpa
  rw [defect_back,Mor.aid_pull]
  have eq : b.slide.x ≫ₐ b.tap.x = (b.hit b.y).x := by
    change (b.down _ _).x ≫ₐ (b.down _ _).x ≫ₐ b.pin.x.hom = (b.down _ _).x ≫ₐ b.pin.x.hom
    rw [← Mor.seq_assoc,f.knit.seq f.room_y f.room_x.1 f.room_x.2]
  have low : b.r b.z - u ≤ L.sb (S.x ⊓ S'.x) := by
    apply f.purse.lower.trans
    apply L.sb_mono
    exact le_inf ((Mor.range_seq_le ..).trans f.purse.covers)
      (by rw [eq]; exact k.trans f'.purse.covers)
  linarith [f.purse.ceiling]

variable {W : Tag C Z}

/-- A commuting row. Equations needed only on v. -/
structure Slide (b : Belt V) (b' : Belt W) (e : Move V W)
    (x : Move (b.rail b.x) (b'.rail b'.x))
    (y : Move (b.rail b.y) (b'.rail b'.y)) : Prop where
  paid : e.Paid
  paidX : x.Paid
  paidY : y.Paid
  tap : x.v ≫ₐ b'.tap.v = b.tap.v ≫ₐ e.v
  slide : y.v ≫ₐ b'.slide.v = b.slide.v ≫ₐ x.v

variable {b' : Belt W} {e : Move V W}
    {i : Move (b.rail b.x) (b'.rail b'.x)}
    {j : Move (b.rail b.y) (b'.rail b'.y)}

lemma Slide.tap_x (s : b.Slide b' e i j) (t : b.Tight L) (t' : b'.Tight L) :
    i.x ≫ₐ b'.tap.x = b.tap.x ≫ₐ e.x :=
  Move.x_eq (t.joint t.room_x) (s.paidX.seq t'.tap) (t.tap.seq s.paid) s.tap

lemma Slide.slide_x (s : b.Slide b' e i j) (t : b.Tight L) (t' : b'.Tight L) :
    j.x ≫ₐ b'.slide.x = b.slide.x ≫ₐ i.x :=
  Move.x_eq (t.joint t.room_y) (s.paidY.seq t'.slide) (t.slide.seq s.paidX) s.slide

lemma Slide.spill {S : Share V} {T : Share W} {u : ℝ} (s : b.Slide b' e i j)
    (f : b.Filled L S u) (f' : b'.Filled L T u) :
    L ((e.v.push S.v).defect T.v) ≤ u ∧
    L ((e.x.push S.x).defect T.x) ≤ 2*u := by
  refine ⟨?_, f.purse.spill _ _ _ _ (s.tap_x f.toTight f'.toTight) f'.purse.covers⟩
  have h : e.v.push b.tap.v.range ≤ T.v := by
    rw [← Mor.range_seq,← s.tap]
    exact (Mor.range_seq_le ..).trans f'.holds.in_
  have g := L.sb_mono (le_inf f.holds.in_ (e.v.push_le_iff.mp h))
  change L.sb b.tap.v.range ≤ _ at g
  rw [defect_back]
  linarith [f.cost]
