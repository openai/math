module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Raw reads

Interface for common width, lens and cost calculations in P8 and P7.
Any raw read (`Read`) is a family of cuts on the slot, coherent under
width change and split according to location; the P8 predicate reads
will be one example, the P7 response cuts another. For lens results we
will also need a form of coherence under peeling, not defined here.

The family has values at **all** real widths; those not broad are dummies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter

variable {R : Arith} {K : Sky} (S : Seat R K) (C : R.Bundle)

abbrev Ink := ∀ w : ℝ, S.Ecut C w

/-- Eventual equality of two width-indexed families. -/
def Same (x y : S.Ink C) : Prop := ∀ᶠ w in atTop, x w = y w

/-- The full slot as a raw read. -/
def fill (F : Profile K.G) : S.Ink C := fun w ↦ S.slot C w F

/-- Static cylinder restricted to the slot. -/
def draw (F : Profile K.G) (X : C.Cutᵒᵈ) : S.Ink C :=
  fun w ↦ S.slot C w F ⊓ S.st C w X

variable (F : Profile K.G)

/-- Location splitting, at one broad width. -/
def Split (w : ℝ) (X : S.Ecut C w) : Prop :=
  ∀ s : Set K.Z, ∀ hs : MeasurableSet s,
    X ⊓ S.slot C w (F.restrict hs) ⊔ X ⊓ S.slot C w (F.restrict hs.compl) = X

/-- Conditions on a raw read for widths above `W`. -/
structure ReadAbove (x : S.Ink C) (W : ℝ) : Prop where
  le_slot {w} (hw : W < w) : x w ≤ S.slot C w F
  rad {q v w} (hq : q ∈ S.t.uses) (hv : W < v) (h : v ≤ w) :
    S.rad C q v w (x w) = x v
  split {w} (hw : W < w) : S.Split C F w (x w)

/-- Raw read. -/
def Read (x : S.Ink C) : Prop := S.ReadAbove C F x F.mass

/-- Canonical representative (bottom on dummies). -/
structure Normal (x : S.Ink C) : Prop where
  read : S.Read C F x
  bot {w} (hw : w ≤ F.mass) : x w = ⊥

open Classical in
/-- Extend an eventual family to a raw read. -/
def resize (x : S.Ink C) : S.Ink C :=
  if h : ∃ y, S.Normal C F y ∧ S.Same C x y then h.choose else ⊥

/-- Crop a read to a smaller slot (by intersection). -/
def crop (x : S.Ink C) : S.Ink C :=
  S.resize C F (x ⊓ S.fill C F)

/-- Characterization of the occupancy (up to ae equality). -/
def Occupation (x : S.Ink C) (f : Profile K.G) : Prop :=
  ∀ w, F.mass < w → ∀ s : Set K.Z, ∀ hs : MeasurableSet s,
    rk (x w ⊓ S.slot C w (F.restrict hs)) = (f.restrict hs).mass

open Classical in
/-- Occupancy of a raw read (in absolute units; at most coefficient rank
times thickness, almost everywhere). -/
def occ (x : S.Ink C) : Profile K.G :=
  if h : ∃ f, S.Occupation C F x f then h.choose else 0

/-- Intercept of the height, possibly infinite. -/
def xi (x : S.Ink C) : EReal :=
  let w := F.mass + 1
  S.ht C w (x w) - ↑(w * (S.occ C F x).moment : ℝ)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
