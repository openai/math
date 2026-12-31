module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.IndepPair.Wound
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile

/-!
# Wound pieces in arithmetic

The basic `piece` reads an age depending on a marker; the monotone age
function (of the score) need not be a clipped affine function for this
definition.

Everything uses **active on left**, **passive on right**. Slots take
profiles on labels G; markers belong to the passive register, not the
active tape. The wound pieces are cuts on the product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G] {L : ℝ}

/-- The profile of a scalar piece. -/
abbrev stamp (I : FBand L) (β : G) (a : ℝ) : Profile G :=
  .colored I.lo I.hi {β} a

variable {R : Arith} [R.Coherent] (X Y : R.Bundle)

/-- One wound piece at one label (using age function `f`). -/
def piece (slot : Profile G → X.Cut) (I : FBand L) (β : G)
    (f : ℝ → ℝ) (M : Score2 Y.Cut) : (X.tensor Y).Cut :=
  (Sb.pair X.gen Y.gen).wound (fun t => slot (stamp I β (f t))) M.toScore

lemma piece_const (slot : Profile G → X.Cut) (I : FBand L) (β : G)
    (a : ℝ) (M : Score2 Y.Cut) :
    piece X Y slot I β (fun _ => a) M = (Sb.pair X.gen Y.gen).left (slot (stamp I β a)) :=
  IndepPair.wound_const ..

/-- Assemble the wound slot tuple, allowing label-dependent age functions. -/
def pieces (slot : Profile G → X.Cut) (I : FBand L)
    (f : G → ℝ → ℝ) (M : G → Score2 Y.Cut) (β : G) : (X.tensor Y).Cut :=
  piece X Y slot I β (f β) (M β)

/-- Clipped fraction for strike `z`. -/
def sel (κ z t : ℝ) : ℝ := min (max ((t-z)/κ) 0) 1

/-- Winding cut at strike `z`, on a set of labels `C`. -/
def wind (slot : Profile G → X.Cut) (I : FBand L)
    (C : Set G) (M : G → Score2 Y.Cut) (a κ z : ℝ) : (X.tensor Y).Cut :=
  ⨆ β ∈ C, piece X Y slot I β (fun t => a * sel κ z t) (M β)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
