module

public import OAI.Analysis.PermutationMatrix

/-!
# Matrix recipes for bounded-depth composites over one ring

In *Arithmetic estimates* H.12 and 11.2; put elementary steps at leaves. This allows e.g. tensoring
operators built on different spaces, while tracking an explicit depth notion
sufficient to bound costs.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open scoped Kronecker

@[expose] public section

abbrev Leaves (R : Type) := ∀ {X : Type} [Fintype X] [DecidableEq X], Matrix X X R → Prop

variable {R : Type} [CommRing R]

/-- `Knot P n M`: matrix obtained by a recipe of depth at most `n`. -/
inductive Knot (P : Leaves R) : ℕ → ∀ {X : Type} [Fintype X] [DecidableEq X],
    Matrix X X R → Prop
  | seed {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X R} :
      P A → Knot P n A
  | perm {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] (g : Equiv.Perm X) :
      Knot P n (g.pmat R)
  | single {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] (i j : X) :
      Knot P n (Matrix.single i j 1)
  | zero {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] :
      Knot P n (0 : Matrix X X R)
  | neg {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X R} :
      Knot P n A → Knot P (n + 1) (-A)
  | add {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X R} :
      Knot P n A → Knot P n B → Knot P (n + 1) (A + B)
  | mul {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X R} :
      Knot P n A → Knot P n B → Knot P (n + 1) (A * B)
  | kron {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
      {Y : Type} [Fintype Y] [DecidableEq Y] {A : Matrix X X R} {B : Matrix Y Y R} :
      Knot P n A → Knot P n B → Knot P (n + 1) (A ⊗ₖ B)
  | reindex {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
      {Y : Type} [Fintype Y] [DecidableEq Y] {A : Matrix X X R} (e : X ≃ Y) :
      Knot P n A → Knot P (n + 1) (A.reindex e e)

def Splice (P : Leaves R) (n : ℕ) {X : Type} [Fintype X] [DecidableEq X]
    (U : (Matrix X X R)ˣ) : Prop :=
  Knot P n U.val ∧ Knot P n (U⁻¹).val

end

public section

variable {R : Type} [CommRing R] {P : Leaves R} {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

variable {A : Matrix X X R}

lemma Knot.one : Knot P n (1 : Matrix X X R) := by
  rw [← Equiv.pmat_one]
  exact .perm _

lemma Knot.succ (h : Knot P n A) : Knot P (n + 1) A := by
  induction h with
  | seed h => exact .seed h
  | perm => exact .perm _
  | single => exact .single ..
  | zero => exact .zero
  | neg _ ih => exact ih.neg
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig
  | kron _ _ ih ig => exact ih.kron ig
  | reindex _ _ ih => exact ih.reindex _

lemma Knot.mono (h : Knot P n A) {n' : ℕ} (le : n ≤ n') : Knot P n' A := by
  induction n', le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.succ

lemma Knot.list_prod {l : List (Matrix X X R)} (h : ∀ a ∈ l, Knot P n a) :
    Knot P (n + l.length) l.prod := by
  induction l with
  | nil => exact Knot.one
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons]
    simp only [List.forall_mem_cons] at h
    exact (h.1.mono (Nat.le_add_right ..)).mul (ih h.2)

variable {U V : (Matrix X X R)ˣ}

lemma Splice.one : Splice P n (1 : (Matrix X X R)ˣ) := ⟨.one, .one⟩

lemma Splice.inv (h : Splice P n U) : Splice P n U⁻¹ :=
  ⟨h.2, h.1⟩

lemma Splice.mul (h : Splice P n U) (g : Splice P n V) : Splice P (n + 1) (U * V) :=
  ⟨h.1.mul g.1, g.2.mul h.2⟩

lemma Splice.mono (h : Splice P n U) {n' : ℕ} (le : n ≤ n') : Splice P n' U :=
  ⟨h.1.mono le, h.2.mono le⟩

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
