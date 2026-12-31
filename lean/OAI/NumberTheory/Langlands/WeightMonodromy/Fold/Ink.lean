module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Map
public import OAI.NumberTheory.Langlands.AR.Defs
public import OAI.NumberTheory.Langlands.Approach
public import OAI.NumberTheory.Langlands.AR.Stationary
public import OAI.NumberTheory.Langlands.BandPhase
public import OAI.NumberTheory.Langlands.MeasureDefs

/-!
# Qualitative interpolation API
-/

@[expose] public section

noncomputable section

/-!
## Tile rows in arithmetic systems

The desk is an additive functor from thick rows into the symbols of an AR.
We use total units with rank of a tile equal to its width times the field degree.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold

open scoped Ac
open Thick

variable {V : Type} {n : V → ℝ}

structure Desk (R : AR n) where
  row : AF plan.rows R.C

namespace Desk

variable {R : AR n} (d : Desk R)

/-- Row sizes given by label rates. -/
def Regular : Prop :=
  ∀ X, len R.G (R.gen (d.row X)) = scale.rate (plan.label X).lab

variable (K : GField) (p : Nat.Primes) (D : ℝ)

/-- The tile row. -/
abbrev tile : R.C :=
  d.row (Thick.tile K p D).row

/-- Arrow from the residue port. -/
def res (b : Thick.Port K) : Mor (d.row b.row) (d.tile K p D) :=
  d.row.map (residue K p D b)

/-- Projection cutting digits. Use with nonnegative widths, D'+total ≤ D. -/
def proj (D' : ℝ) (δ : Digits) : Mor (d.tile K p D) (d.tile K p D') :=
  d.row.map (project K p D D' δ)

/-- A digit arm. -/
def digit (q : Nat.Primes) (w : ℝ) : Sb (R.gen (d.tile K p D)) :=
  (R.gen.map (d.res K p D (Thick.tile K q w))).push ⊤

/-- Join the digit arms. -/
def digits (δ : Digits) : Sb (R.gen (d.tile K p D)) :=
  δ.support.sup (fun q => d.digit K p D q (δ q))

end Desk

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold

/-!
## Desk API

Public consequences of the digit calculus.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold

open Thick

variable {V : Type} {n : V → ℝ} {R : AR n}

namespace Desk

/-- Valid digit cut, allowing an additional restriction. -/
structure Cut (D D' : ℝ) (δ : Digits) : Prop where
  nonneg : 0 ≤ D'
  widths : 0 ≤ δ
  le : D' + δ.total ≤ D

/-- Digit laws at any tile coordinates K,p. -/
structure DigitsLaw (d : Desk R) (K : GField) (p : Nat.Primes) : Prop where
  len_tile (D) :
    len R.G (R.gen (d.tile K p D)) = K.d * max D 0
  len_digit (D q w) :
    (len R.G).sb (d.digit K p D q w) = K.d * max (min D w) 0
  len_digits (D) {δ : Digits} (h : 0 ≤ δ) :
    (len R.G).sb (d.digits K p D δ) = K.d * max (min D δ.total) 0
  mono_digit (D q) :
    Monotone (d.digit K p D q)
  proj_epic {D D' δ} (h : Cut D D' δ) :
    (R.gen.map (d.proj K p D D' δ)).Epic
  proj_digit {D D' δ} (h : Cut D D' δ) (q w) :
    (R.gen.map (d.proj K p D D' δ)).push (d.digit K p D q w) = d.digit K p D' q (w - δ q)
  proj_ker {D D' δ} (h : Cut D D' δ) (he : D' + δ.total = D) :
    (R.gen.map (d.proj K p D D' δ)).ker = d.digits K p D δ

/-- A regular desk, together with its digit laws. -/
structure Law (d : Desk R) : Prop where
  regular : d.Regular
  digits (K : GField) (p : Nat.Primes) : d.DigitsLaw K p

end Desk

/-- Digit calculation theorem. -/
class DeskResults : Prop where
  law {V : Type} {n : V → ℝ} {R : AR n} {d : Desk R} : d.Regular → d.Law

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold

/-!
## Local rectangles on tiles

Interface used for assembling interpolation. The additional, more precise *local*
properties (contact, phases, action of scalar matrices, calibration) are separate;
the interpolation uses only a minimal set of laws and the slot placement estimates.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold

open Thick

variable {V : Type} {n : V → ℝ} {R : AR n}
variable {d : Desk R} {K : GField} {p : Nat.Primes} {v : V}

/-- Local rectangle family, with phase data for the width test. -/
structure Canvas (d : Desk R) (K : GField) (p : Nat.Primes) (v : V) where
  phase : PhaseData K.G
  /-- Augmented rectangle (master) with digits. -/
  plus : (D : ℝ) → StepProfile K.G → Digits → Win.Track (R.win v (d.tile K p D))

namespace Canvas

variable (C : Canvas d K p v)

/-- Rectangle, no digits. -/
def rect (D : ℝ) (x : StepProfile K.G) : Win.Track (R.win v (d.tile K p D)) :=
  C.plus D x 0

/-- Local master axioms. -/
structure Law (s : R.Stationary) : Prop where
  clock (D x) {δ : Digits} (hδ : 0 ≤ δ) (a b t) :
    (s.clock v _).move t (C.plus D x δ a b) = C.plus D x δ (a + t) (b + t)
  fit {D x} {δ : Digits} (hδ : 0 ≤ δ) (h : C.phase.cost x + δ.total ≤ D) :
    Win.Strict _ (C.plus D x δ) (x.mass + K.d * δ.total)
  zero (D) {δ : Digits} (hδ : 0 ≤ δ) :
    C.plus D 0 δ = R.sp v (d.digits K p D δ)
  join {D x y} {δ δ' : Digits} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
      (hfit : C.phase.cost (x ⊔ y) + (δ ⊔ δ').total ≤ D) :
    Win.Close (C.plus D (x ⊔ y) (δ ⊔ δ')) (C.plus D x δ ⊔ C.plus D y δ')
  project_plus {D D' δ} (h : Desk.Cut D D' δ) (x) {ε : Digits} (hε : 0 ≤ ε) (a b) :
    (((R.win v).map (d.proj K p D D' δ)).seg a b).push (C.plus D x (ε + δ) a b) =
      C.plus D' x ε a b

end Canvas

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold

/-!
## Generic placements

Output interpolation interface, qualitative part. Every static profile has an
unconditional generic mark (including when no local width test passes). Quantitative
costs are separate.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold

open Thick

variable {V : Type} {n : V → ℝ} {R : AR n}
variable {d : Desk R} {K : GField} {p : Nat.Primes} {v : V}

/-- Rectangles on the generic side. -/
structure Ink (d : Desk R) (K : GField) (p : Nat.Primes) where
  mark : (D : ℝ) → StepProfile K.G → Sb (R.gen (d.tile K p D))

namespace Ink

variable (i : Ink d K p)

/-- Augmented mark with digits. -/
def plus (D : ℝ) (x : StepProfile K.G) (δ : Digits) : Sb (R.gen (d.tile K p D)) :=
  i.mark D x ⊔ d.digits K p D δ

/-- Laws not mentioning the locals. -/
structure Law : Prop where
  approx (D x) : R.Approximable (i.mark D x)
  zero (D) : i.mark D 0 = ⊥
  join (D x y) : i.mark D (x ⊔ y) = i.mark D x ⊔ i.mark D y
  len_le (D x) : (len R.G).sb (i.mark D x) ≤ x.mass
  project {D D' δ} (h : Desk.Cut D D' δ) (x) :
    (R.gen.map (d.proj K p D D' δ)).push (i.mark D x) = i.mark D' x

/-- Agreement on specialization to one canvas. -/
structure Paints (C : Canvas d K p v) : Prop where
  plus_approaches (D x) {δ : Digits} (hδ : 0 ≤ δ) :
    R.Approaches v (i.plus D x δ) (C.plus D x δ)
  plus_sp {D x} {δ : Digits} (hδ : 0 ≤ δ) (h : C.phase.cost x + δ.total ≤ D) :
    R.sp v (i.plus D x δ) = C.plus D x δ
  plus_len {D x} {δ : Digits} (hδ : 0 ≤ δ) (h : C.phase.cost x + δ.total ≤ D) :
    (len R.G).sb (i.plus D x δ) = x.mass + K.d * δ.total

@[simp]
lemma plus_zero (D x) : i.plus D x 0 = i.mark D x := by
  simp [plus, Desk.digits]

variable {i} {C : Canvas d K p v}

lemma Paints.approaches (hi : i.Paints C) (D x) :
    R.Approaches v (i.mark D x) (C.rect D x) := by
  rw [← plus_zero]
  exact hi.plus_approaches D x le_rfl

lemma Paints.sp (hi : i.Paints C) {D x} (h : C.phase.cost x ≤ D) :
    R.sp v (i.mark D x) = C.rect D x := by
  rw [← plus_zero]
  apply hi.plus_sp le_rfl
  simpa [Digits.total] using h

lemma Paints.len (hi : i.Paints C) {D x} (h : C.phase.cost x ≤ D) :
    (len R.G).sb (i.mark D x) = x.mass := by
  have h' : C.phase.cost x + (0 : Digits).total ≤ D := by simpa [Digits.total] using h
  rw [← plus_zero, hi.plus_len le_rfl h']
  simp [Digits.total]

variable (i)

/-- Full qualitative interpolation output. -/
structure Good (Cs : (v : V) → Canvas d K p v) : Prop extends i.Law where
  paints (v : V) : i.Paints (Cs v)

end Ink

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold
