module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Matrix

namespace Gen

/-- Base set of wires with specified placement. -/
@[implicit_reducible]
def pulse {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (net : Tensor.Layout ℝ X) : Gen X where
  portLayout := { port := X, net := net }
  mat := (1 : Matrix X X ℂ)
  surj := Surj.one

/-- Small generator with price error allowance and size allowance.

Informally, rows lie in the span of rows of a tagged sum of products of
single wires. Its total number of rows must fit within the size allowance.
Charging an error as well at each sum lets us pay for tags. Arbitrary linear
operations are allowed on rows (not on the column indices).

For a presentation p (with equations), test p.gen. The equations
do not themselves need to be controlled beyond this. -/
inductive Small : {X : Type} → Gen X → ℝ → ℝ → Prop
  | mono {X : Type} {g : Gen X} {a m b n : ℝ}
      (s : Small g a m) (h : a ≤ b) (k : m ≤ n) : Small g b n
  | wire (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
      Small (Gen.wire y X) 0 (Fintype.card X)
  | pulse {X : Type} [Fintype X] [Nonempty X] [DecidableEq X] (net : Tensor.Layout ℝ X) :
      Small (Gen.pulse net) 0 (Fintype.card X)
  | void {X : Type} [IsEmpty X] (g : Gen X) : Small g 0 0
  | push {X Y : Type} [Fintype X] {g : Gen X} {a m : ℝ} (s : Small g a m)
      (M : Matrix Y X ℂ) (h : Surj M) : Small (g.push M h) a m
  | rows {X Y : Type} {g : Gen X} {a m : ℝ} (s : Small g a m)
      (f : Y → X) (h : Function.Injective f) : Small (g.rows f h) a m
  | prod {X Y : Type} {g : Gen X} {k : Gen Y} {a m b n : ℝ}
      (s : Small g a m) (t : Small k b n) :
      Small (g.prod k) (a+b) (m*n)
  | sigma {I : Type} [Fintype I] [Nonempty I] {X : I → Type} {g : ∀ i, Gen (X i)}
      {a : ℝ} {m : I → ℝ} (s : ∀ i, Small (g i) a (m i))
      (r : ℝ) (hr : ∀ i, (g i).portLayout.rad ≤ r) :
      Small (Gen.sigma g) (a + 4 * r * Real.log (Fintype.card I)) (∑ i, m i)

lemma Small.err_nonneg {X : Type} {g : Gen X} {a m : ℝ}
    (s : Small g a m) : 0 ≤ a := by
  induction s with
  | mono _ h _ ih => exact ih.trans h
  | wire | pulse | void => exact le_rfl
  | push | rows => assumption
  | prod _ _ ih j => exact add_nonneg ih j
  | @sigma I _ _ _ g _ _ _ r hr ih =>
    let i : I := Classical.ofNonempty
    exact add_nonneg (ih i) (mul_nonneg
      (mul_nonneg (by norm_num) ((g i).portLayout.rad_nonneg.trans (hr i)))
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))))

lemma Small.size_nonneg {X : Type} {g : Gen X} {a m : ℝ}
    (s : Small g a m) : 0 ≤ m := by
  induction s with
  | mono _ _ h ih => exact ih.trans h
  | wire | pulse => exact Nat.cast_nonneg _
  | void => exact le_rfl
  | push | rows => assumption
  | prod _ _ ih j => exact mul_nonneg ih j
  | sigma _ _ _ ih => exact Finset.sum_nonneg fun i _ => ih i
