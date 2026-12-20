module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sticky

/-- Pair of batches: main, store. -/
inductive Bin
| main
| store
deriving DecidableEq, Repr

open Bin

def IsSign (x : ℝ) := x = 1 ∨ x = -1

lemma IsSign.abs {x} (h : IsSign x) : |x| = 1 := by rcases h with rfl | rfl <;> simp
lemma IsSign.square {x} (h : IsSign x) : x^2 = 1 := by rcases h with rfl | rfl <;> norm_num
lemma IsSign.le {x} (h : IsSign x) : x ≤ 1 := (le_abs_self _).trans h.abs.le
lemma IsSign.ge {x} (h : IsSign x) : -1 ≤ x := (abs_le.mp h.abs.le).1

/-- Labels depending on batch, velocity and jitter. -/
abbrev Label := Bin → ℝ → ℝ → ℝ

/-- Batch offsets and slopes. -/
@[ext]
structure Card where
  b : Bin → ℝ
  m : Bin → ℝ

def Card.stripe (A : Card) (k : ℝ) : Label := fun i v z => k*v + A.b i + A.m i*z


/-- Sort direction. Positive d means main above store;
positive m means slope nonnegative. -/
structure Dir where
  d : ℝ
  m : Bin → ℝ
  sign : IsSign d
  slope (i) : IsSign (m i)

def Dir.b (D : Dir) : Bin → ℝ
  | main => D.d
  | store => -D.d

namespace Card

/-- Sorting condition with slope margin h. -/
structure Sorted (A : Card) (D : Dir) (h : ℝ) : Prop where
  gap : |A.m main| + |A.m store| ≤ D.d * (A.b main - A.b store)
  slope (i) : h ≤ D.m i * A.m i

/-- Ideal rank update. -/
def rank (A : Card) (D : Dir) (h : ℝ) : Card :=
  ⟨fun i => A.b i - h * D.b i, fun i => A.m i - h * D.m i⟩

lemma Sorted.weaken {A : Card} {D h h'} (q : A.Sorted D h) (l : h' ≤ h) :
    A.Sorted D h' := ⟨q.gap, fun i => l.trans (q.slope i)⟩

lemma Sorted.slope_eq {A : Card} {D} (q : A.Sorted D 0) (i) :
    |A.m i| = D.m i * A.m i := by
  rw [← abs_of_nonneg (q.slope i)]
  rw [abs_mul, (D.slope i).abs, one_mul]

lemma Sorted.after {A : Card} {D h} (q : A.Sorted D h) (l : 0 ≤ h) :
    (A.rank D h).Sorted D 0 := by
  have sm i : 0 ≤ D.m i * (A.rank D h).m i := by
    dsimp [rank]
    linear_combination q.slope i + h*(D.slope i).square
  have ab i : |(A.rank D h).m i| = |A.m i| - h := by
    calc
      _ = |D.m i * (A.rank D h).m i| := by rw [abs_mul, (D.slope i).abs, one_mul]
      _ = _ := by
        rw [abs_of_nonneg (sm i), (q.weaken l).slope_eq]
        dsimp [rank]
        linear_combination -h*(D.slope i).square
  refine ⟨?_, sm⟩
  rw [ab, ab]
  dsimp [rank, Dir.b]
  linear_combination q.gap + 2*h*D.sign.square

def lift (A : Card) (c : ℝ) : Card :=
  ⟨fun i => A.b i + c, A.m⟩

end Card

/-- Scalar for main pulse, sign s. -/
def bump (s t h : ℝ) : Bin → ℝ
  | main => s*(t+2*h)
  | store => 0

namespace Card

/-- Apply pulse shifts. -/
def pulse (A : Card) (s t h : ℝ) : Card :=
  ⟨fun i => A.b i + bump s t h i, fun i => A.m i + s*h⟩

/-- Undo only the scalar shift. -/
def revert (A : Card) (s t h : ℝ) : Card :=
  ⟨fun i => A.b i - bump s t h i, A.m⟩

/-- Full branch of the machine step. -/
def kick (A : Card) (s t h : ℝ) (D : Dir) :=
  ((A.pulse s t h).rank D h).revert s t h

lemma b_kick (A : Card) (s t h D i) :
    (A.kick s t h D).b i = A.b i - h*D.b i := by
  dsimp [kick, revert, rank, pulse]
  ring

lemma m_kick (A : Card) (s t h D i) :
    (A.kick s t h D).m i = A.m i + s*h - h*D.m i := rfl

end Card

def halfSum (f g : Label) : Label := fun i v z => (f i v z + g i v z) / 2

end OAI.NumberTheory.RankCircuits.Sticky
