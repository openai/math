module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.LiteralRules

/-!
# Polynomial arrays at common total scale

Keeping the hypotheses transparent: sequence of arrays of presentations,
possibly heterogeneous (unequal dimensions/empty indices allowed).
At each index we pass to the sigma presentation. We impose polynomial
index count, the usual presentation budgets on this *combined* family,
and field membership.

Raw evaluated totals: use stamps for any column independently; to sum,
require their radii to satisfy a common bound (Calm). No uniform
lower bound on sizes of columns.

Building on TensorArrays; based also on Schanuel.Presentation.DirectSum, Schanuel.Presentation.SumTransfer
for related arrays at fixed register.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Run

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.Analysis
open Matrix Filter Topology

variable {ι : Type}

/-- Output frames, one per column. -/
abbrev Band (J : Frame ι) := ∀ i, Frame (J i)

variable {J : Frame ι}

abbrev Pages (X : Band J) := ∀ i j, Tablet (X i j)

abbrev Maps (X Y : Band J) := ∀ i, Mats (X i) (Y i)

abbrev allSlots (X : Band J) := J.sigma (fun i => (X i).idx)

variable {X Y : Band J}

abbrev fold (p : Pages X) (i) : Tablet (allSlots X i) := .sigma (p i)

abbrev block (M : Maps Y X) : Mats (allSlots Y) (allSlots X) :=
  fun i => blockDiagonal' (M i)

abbrev Palette (p : Pages X) := ∀ i j, (p i j).clay.Ink

abbrev std (p : Pages X) : Palette p := fun _ _ => Clay.std _

abbrev merge (p : Pages X) (q : Pages Y) (M : Maps Y X) : Pages Y :=
  fun i j => (p i j).merge (q i j) (M i j)

abbrev join (p q : Pages X) : Pages X := merge p q 1

abbrev guardAlong (p : Pages X) (q : Pages Y) (M : Maps Y X) : Pages X :=
  fun i j => (p i j).guardAlong (q i j) (M i j)

abbrev meet (p q : Pages X) : Pages X := guardAlong p q 1

abbrev constant (J X : Frame ι) : Band J := fun i => .const _ (X i)
abbrev copies (J : Frame ι) {X : Frame ι} (p : ∀ i, Tablet (X i)) : Pages (constant J X) :=
  fun i _ => p i

structure Row (m : ValuedScale ι) (d : Bulk ι) (p : Pages X) : Prop where
  over i j : (p i j).Over m.K
  clay : FitsClay m d (fun i => (fold p i).clay)
  count : m.Polyn (fun i => Fintype.card (J i))

variable {m : ValuedScale ι} {d : Bulk ι} {p : Pages X}

lemma Row.tray (t : Row m d p) : Tray m d (allSlots X) (fold p) :=
  ⟨t.clay, fun i => (Tablet.Over.sigma _ (t.over i)).2⟩

def Calm (b : ChargeScale ι) (p : Pages X) (a : Palette p) : Prop :=
  ∃ L, ∀ᶠ i in b.U, ∀ j, (a i j).portLayout.rad / b.eps i ≤ L

variable (C : PriceSystem ι)

abbrev Row.lat (t : Row C.mood d p) := t.tray.lat C

def sumWeight (p : Pages X) (a : Palette p) (i : ι) : ℝ :=
  ∑ j, (p i j).weight (C.wheel i) (a i j)

def sumLoss (d : Bulk ι) (p : Pages X) (q : Pages Y) (M : Maps Y X)
    (a : Palette (merge p q M)) (b : Palette q) : RealGerm C.U :=
  trim C.U (fun i => (sumWeight C _ a i - sumWeight C _ b i) / d i)

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Run
