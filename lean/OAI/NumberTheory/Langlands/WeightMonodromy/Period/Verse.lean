module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Story
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Alert
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Grid
public import OAI.NumberTheory.Langlands.Partition

/-!
# Pages to books: the dyad criterion

A dyad is a way to read the original page in two independent parts,
such that a square post and its complement are determined respectively
by the first and the second part.

The verse condition: if the square evaluates to an idempotent,
then at a resident ship both of its signs in the book are true
page rays of the two parts — positive direction for part one,
hiding direction for part two.

`Repeats` (on page rays themselves) expresses vertical grading
compatibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

abbrev Run.Square (r : Run) (M : ℕ → Type) := r.kit.Square r.C.side M

structure Dyad (r : Run) (M : ℕ → Type) where
  sq : r.Square M
  A : ℕ → Type
  B : ℕ → Type
  read (i : ℕ) (m : M i) : r.Page i ≃ A i × B i
  left (i m x y) : (read i m x).1 = (read i m y).1 → sq i m x = sq i m y
  right (i m x y) :
    (read i m x).2 = (read i m y).2 → (1-sq) i m x = (1-sq) i m y

variable {r : Run}

namespace Dyad

variable {M : ℕ → Type} (q : Dyad r M)

def lit (i) (m : M i) : Reading (r.Page i) :=
  Reading.ofProd (q.read i m)

def shade (i) (m : M i) : Reading (r.Page i) :=
  Reading.ofProd ((q.read i m).trans (.prodComm ..))

theorem lit_same (i m x y) :
    (q.lit i m).part.same x y ↔ (q.read i m x).1 = (q.read i m y).1 :=
  Iff.rfl

theorem shade_same (i m x y) :
    (q.shade i m).part.same x y ↔ (q.read i m x).2 = (q.read i m y).2 :=
  Iff.rfl

def mat {R : Type} [Ring R] (p : Postal r.kit M R) : Matrix r.C.I r.C.I R :=
  p.square _ q.sq

end Dyad

namespace Bay

variable (b : Bay r)

abbrev Radio := (w : ℕ → PosReal) → b.Rays (b.S.win w).Flags

structure Repeats (R : b.Radio) : Prop where
  grades {w v} (D : WidthDiv UFrame.omega w v) {θ}
      (hw : b.Resident w θ) (hv : b.Resident v θ) (q : b.Scan) :
    b.S.Grades D ((R w).pos θ q) ((R v).pos θ q) ∧
    b.S.Grades D ((R w).neg θ q) ((R v).neg θ q)

namespace Story

variable {b} (g : b.Story)

structure Verse (R : b.Radio) : Prop where
  dyad (s : Spool) {θ} (hr : b.Resident s.width θ)
      (q : Dyad r b.Mark) (h : IsIdempotentElem (q.mat (g.post s))) :
    (g.book s θ).pos (q.mat (g.post s)) = (R s.width).pos θ q.lit ∧
    (g.book s θ).neg (q.mat (g.post s)) = (R s.width).neg θ q.shade

end Story

end Bay

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
