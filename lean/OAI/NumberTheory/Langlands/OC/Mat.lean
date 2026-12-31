module

public import OAI.NumberTheory.Langlands.OC.Space
public import Mathlib.Data.Matrix.Basic

/-!
# Matrices at the ordinary coordinate scale

For Paper 1 Def. `amb:ordinary`.
A raw sequence, with no boundedness or equivalence built in. Outputs are rows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.OC

variable {s : Scale}

/-- A varying matrix, with outputs indexing rows. -/
abbrev Mat (X Y : Space s) (R : Type) :=
  (i : s.ι) → Matrix (Y.basis i) (X.basis i) R

namespace Mat

variable {R S : Type} {X Y Z W : Space s}

theorem ext {A B : Mat X Y R} (h : ∀ i y x, A i y x = B i y x) : A = B := by
  funext i
  exact Matrix.ext (h i)

def map (A : Mat X Y R) (f : R → S) : Mat X Y S :=
  fun i ↦ (A i).map f

def seq [Semiring R] (A : Mat X Y R) (B : Mat Y Z R) : Mat X Z R :=
  fun i ↦ B i * A i

def tensor [Mul R] (A : Mat X Y R) (B : Mat Z W R) : Mat (X.tensor Z) (Y.tensor W) R :=
  fun i ↦ Matrix.of fun y x ↦ A i y.1 x.1 * B i y.2 x.2

def transpose (A : Mat X Y R) : Mat Y X R := fun i ↦ (A i).transpose

section structural

variable [Zero R] [One R]

open Classical in
def ofFn (f : (i : s.ι) → X.basis i → Y.basis i) : Mat X Y R :=
  fun i ↦ Matrix.of fun y x ↦ if f i x = y then 1 else 0

def id (X : Space s) : Mat X X R := ofFn fun _ x ↦ x

def braid (X Y : Space s) : Mat (X.tensor Y) (Y.tensor X) R :=
  ofFn fun _ x ↦ (x.2, x.1)

def assoc (X Y Z : Space s) : Mat ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z)) R :=
  ofFn fun _ x ↦ (x.1.1, x.1.2, x.2)

def lUnit (X : Space s) : Mat ((Space.unit s).tensor X) X R := ofFn fun _ x ↦ x.2

def rUnit (X : Space s) : Mat (X.tensor (Space.unit s)) X R := ofFn fun _ x ↦ x.1

end structural

theorem map_apply (A : Mat X Y R) (f : R → S) (i) : (A.map f) i = (A i).map f := rfl

theorem seq_apply [Semiring R] (A : Mat X Y R) (B : Mat Y Z R) (i) :
    A.seq B i = B i * A i := rfl

theorem tensor_apply [Mul R] (A : Mat X Y R) (B : Mat Z W R) (i y x) :
    A.tensor B i y x = A i y.1 x.1 * B i y.2 x.2 := rfl

theorem transpose_apply (A : Mat X Y R) (i) : A.transpose i = (A i).transpose := rfl

open Classical in
theorem ofFn_apply [Zero R] [One R] (f : (i : s.ι) → X.basis i → Y.basis i) (i y x) :
    ofFn (R := R) f i y x = if f i x = y then 1 else 0 := rfl

theorem id_apply [Zero R] [One R] (X : Space s) (i) [DecidableEq (X.basis i)] :
    id (R := R) X i = 1 := by
  ext y x
  simp [Matrix.one_apply, id, ofFn_apply, eq_comm (a := y)]

end Mat

end OAI.NumberTheory.Langlands.OC
