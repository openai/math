module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.View
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
public import OAI.NumberTheory.Langlands.RankSpan

/-!
# Target tape and raw grades
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

variable {I : Type} {A : I → Base}

/-- A family of arrows on physical tapes (`w → u`). -/
abbrev Arrows (V : ∀ i, View (A i)) (w u : ℝ) :=
  ∀ i, Mor ((V i).T w).obj ((V i).T u).obj

/-- Grading output, without laws. -/
structure Target (V : ∀ i, View (A i)) (B : Base) where
  /-- Final tape. -/
  t : ETape B.P 0.54
  /-- Raw graded lattice (before trimming to visible cuts). -/
  Raw (w : ℝ) : Type
  [rawLat (w) : CompleteLattice (Raw w)]
  [rawRank (w) : Ranked (Raw w)]
  [rawOK (w) : CutOK (Raw w)]
  /-- Partial rank isomorphism to final cuts. -/
  span (w) : RankSpan (Raw w) (t.T w).Cut
  /-- Grade and limit (any cut family). -/
  gut (w) (x : ∀ i, (V i).Cut w) : Raw w
  /-- Grade and limit (any window family). -/
  wet (w p a b) (x : ∀ i, (V i).Win w p a b) : Sb (B.P.reduce p a b (t.T w).obj)
  /-- Transport integral arrows (e.g., radices or gates) respecting the filtration. -/
  lift (w u) (f : Arrows V w u) : Mor (t.T w).obj (t.T u).obj
  /-- Corresponding (generic) raw-lattice action by direct image. -/
  push (w u) (f : Arrows V w u) : Raw w → Raw u

namespace Target

attribute [instance] rawLat rawRank rawOK

variable {V : ∀ i, View (A i)} {B : Base} (Y : Target V B)

abbrev Cut (w : ℝ) := (Y.t.T w).Cut

abbrev Win (w : ℝ) (p : Nat.Primes) (a b : ℝ) : Type :=
  Sb (B.P.reduce p a b (Y.t.T w).obj)

abbrev sp (w : ℝ) (p : Nat.Primes) (a b : ℝ) :
    Y.Cut w → Y.Win w p a b :=
  B.P.sp p a b (Y.t.T w)

/-- Raw box cut. -/
def box (w : ℝ) (D : Box 0.54) : Y.Raw w :=
  Y.gut w fun i => (V i).box w D

/-- Final box cut (evaluation image). -/
abbrev finalBox (w : ℝ) (D : Box 0.54) : Y.Cut w :=
  (Y.t.evG D w).range

abbrev liftG (w u : ℝ) (f : Arrows V w u) :
    Mor (Y.t.T w).gen (Y.t.T u).gen :=
  (Y.t.T w).map _ (Y.lift w u f)

/-- Raw action of a radix. -/
def rad (p : Nat.Primes) (u w : ℝ) : Y.Raw w → Y.Raw u :=
  Y.push w u fun i => (V i).rad p u w

end Target

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
