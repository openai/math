module

public import OAI.NumberTheory.Langlands.Rack.Side
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Side-dependent operations and finite bounds
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Rack.Side

variable {X Y : Type*} [Lattice X] (i : Side) {x y z : X}

lemma refl (x : X) : i.LE x x := by cases i <;> exact le_rfl

lemma trans (h : i.LE x y) (k : i.LE y z) : i.LE x z := by
  cases i
  · exact le_trans h k
  · exact le_trans k h

lemma antisymm (h : i.LE x y) (k : i.LE y x) : x = y := by
  cases i
  · exact le_antisymm h k
  · exact le_antisymm k h

lemma le_bound_left (x y : X) : i.LE x (i.bound x y) := by cases i <;> simp

lemma le_bound_right (x y : X) : i.LE y (i.bound x y) := by cases i <;> simp

lemma bound_le (h : i.LE x z) (k : i.LE y z) : i.LE (i.bound x y) z := by
  cases i
  · exact sup_le h k
  · exact le_inf h k

variable {α : Type*} {s : Finset α}

def collect (hs : s.Nonempty) (f : α → X) : X :=
  match i with
  | .pos => s.sup' hs f
  | .neg => s.inf' hs f

lemma le_collect (hs : s.Nonempty) (f : α → X) {a} (ha : a ∈ s) :
    i.LE (f a) (i.collect hs f) := by
  cases i
  · exact Finset.le_sup' f ha
  · exact Finset.inf'_le f ha

lemma collect_le (hs : s.Nonempty) {f : α → X} (h : ∀ a ∈ s, i.LE (f a) x) :
    i.LE (i.collect hs f) x := by
  cases i
  · exact Finset.sup'_le hs _ h
  · exact Finset.le_inf' hs _ h

lemma collect_mono (hs : s.Nonempty) {f g : α → X} (h : ∀ a ∈ s, i.LE (f a) (g a)) :
    i.LE (i.collect hs f) (i.collect hs g) :=
  i.collect_le hs fun a ha => i.trans (h a ha) (i.le_collect hs _ ha)

lemma collect_congr (hs : s.Nonempty) {f g : α → X} (h : ∀ a ∈ s, f a = g a) :
    i.collect hs f = i.collect hs g :=
  i.antisymm (i.collect_mono hs (fun a ha => by rw [h a ha]; exact i.refl _))
    (i.collect_mono hs (fun a ha => by rw [h a ha]; exact i.refl _))

lemma collect_insert [DecidableEq α] (hs : s.Nonempty) (f : α → X) (a : α) :
    i.collect (s := insert a s) (by simp) f = i.bound (f a) (i.collect hs f) := by
  cases i
  · exact Finset.sup'_insert hs f
  · exact Finset.inf'_insert hs f

lemma collect_singleton (f : α → X) (a : α) :
    i.collect (s := {a}) (by simp) f = f a := by
  cases i <;> simp [collect]

lemma map_collect [Lattice Y] (hs : s.Nonempty) (j : Side)
    (g : X → Y) (hg : ∀ x y, g (i.bound x y) = j.bound (g x) (g y))
    (f : α → X) :
    g (i.collect hs f) = j.collect hs (fun a => g (f a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => rw [collect_singleton, collect_singleton]
  | cons a s h hs ih =>
    simp only [Finset.cons_eq_insert, collect_insert _ hs, hg, ih]

variable [Ranked X]

lemma gap_nonneg (x y : X) : 0 ≤ i.gap x y := by cases i <;> exact Langlands.gap_nonneg ..

lemma gap_nonpos : i.gap x y ≤ 0 ↔ i.LE x y := by cases i <;> exact Langlands.gap_nonpos

lemma gap_eq_zero : i.gap x y = 0 ↔ i.LE x y :=
  (i.gap_nonneg x y).ge_iff_eq'.symm.trans i.gap_nonpos

end OAI.NumberTheory.Langlands.Rack.Side
