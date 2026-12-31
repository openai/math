module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Setup

/-!
# Vectorized matrices in calibration

We work throughout with columns (`Matrix _ Unit _`) for easy rectangular
multiplication. Display axes are column-major. Both left operations
(on rows) and right operations (on columns via transpose) are expressed
by acting from the **left** on entries, as coefficients need not commute.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace OpMat

variable {R I : Type*}

open Matrix

/-- Scalar on an index set. -/
def sc (I : Type*) [Fintype I] [DecidableEq I] [Semiring R] : R →+* Matrix I I R :=
  Matrix.scalar I

/-- Scalar 1×1. -/
abbrev knob [Semiring R] : R →+* Matrix Unit Unit R := sc Unit

/-- Vector as column. -/
def asCol (v : I → R) : Matrix I Unit R :=
  of fun i _ => v i

@[simp]
lemma asCol_apply (v : I → R) (i k) : asCol v i k = v i := rfl

lemma asCol_mulVec {J : Type*} [Fintype J] [Semiring R]
    (M : Matrix I J R) (v : J → R) :
    asCol (M *ᵥ v) = M * asCol v := rfl

variable {d : ℕ}

/-- Vectorized column. -/
def flat (M : BoxMat d R) : Matrix (Axis d) Unit R :=
  asCol M.vec

@[simp]
lemma flat_apply (M : BoxMat d R) (i k) :
    flat M i k = M i.2 i.1 := rfl

lemma flat_map {S : Type*} (M : BoxMat d R) (f : R → S) :
    flat (M.map f) = (flat M).map f := rfl

variable [Semiring R]

section Scalar
variable [Fintype I] [DecidableEq I] {J : Type*}

lemma sc_apply (r : R) (i j : I) :
    sc I r i j = if i = j then r else 0 := by
  simp [sc, scalar_apply, diagonal_apply]

lemma sc_map {S : Type*} [Semiring S] (f : R →+* S) (r : R) :
    (sc I r).map f = sc I (f r) := by
  ext
  simp [sc_apply, apply_ite f]

@[simp]
lemma knob_apply (r : R) (i j) :
    knob r i j = r := by cases i; cases j; simp [knob, sc_apply]

@[simp]
lemma sc_mul_apply (r : R) (M : Matrix I J R) (i j) :
    (sc I r * M) i j = r * M i j := by
  simp [sc]

@[simp]
lemma mul_sc_apply (M : Matrix J I R) (r : R) (j i) :
    (M * sc I r) j i = M j i * r := by
  simp [sc]

lemma sc_shift [Fintype J] [DecidableEq J] (r : R) (M : Matrix I J R)
    (h : ∀ i j, Commute r (M i j)) :
    sc I r * M = M * sc J r := by
  ext i j
  rw [sc_mul_apply, mul_sc_apply]
  exact h i j

lemma sc_shift_map {S : Type*} [CommSemiring S]
    [Fintype J] [DecidableEq J]
    (f : S →+* R) (r : S) (M : Matrix I J S) :
    sc I (f r) * M.map f = M.map f * sc J (f r) :=
  sc_shift _ _ fun _ _ => (Commute.all ..).map f

end Scalar

/-- Row operations. -/
def onRow : BoxMat d R →+* Matrix (Axis d) (Axis d) R where
  toFun M := of fun i j => if i.1 = j.1 then M i.2 j.2 else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [ite_add_ite]
  map_one' := by
    ext ⟨_,_⟩ ⟨_,_⟩
    simp [one_apply, ← ite_and]
  map_mul' _ _ := by
    ext i j
    simp [mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite,
      Finset.sum_ite_irrel]

lemma onRow_apply (M : BoxMat d R) (i j) :
    onRow M i j = if i.1 = j.1 then M i.2 j.2 else 0 := rfl

lemma onRow_map {S : Type*} [Semiring S] (M : BoxMat d R) (f : R →+* S) :
    onRow (M.map f) = (onRow M).map f := by
  ext
  simp [onRow_apply, apply_ite f]

lemma onRow_scalar (r : R) :
    onRow (sc (Fin d) r) = sc (Axis d) r := by
  ext ⟨_,_⟩ ⟨_,_⟩
  simp [onRow_apply, sc_apply, ← ite_and]

lemma flat_mul (M N : BoxMat d R) : flat (M * N) = onRow M * flat N := by
  ext
  simp [mul_apply, onRow_apply, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel]

lemma flat_mul_sc (M : BoxMat d R) (r : R) :
    flat (M * sc (Fin d) r) = flat M * knob r := by
  ext
  simp [knob]

/-- Column operations (also acting on entries from left). -/
def onCol : BoxMat d R →+* Matrix (Axis d) (Axis d) R where
  toFun M := of fun i j => if i.2 = j.2 then M i.1 j.1 else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [ite_add_ite]
  map_one' := by
    ext ⟨_,_⟩ ⟨_,_⟩
    simp [one_apply, ← ite_and, and_comm]
  map_mul' _ _ := by
    ext i j
    simp [mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite,
      Finset.sum_ite_irrel]

lemma onCol_apply (M : BoxMat d R) (i j) :
    onCol M i j = if i.2 = j.2 then M i.1 j.1 else 0 := rfl

/-- Apply a column operation on the left for a right multiplication
when coefficients commute. -/
lemma flat_mul_of_commute (M N : BoxMat d R)
    (h : ∀ i j k, Commute (M i j) (N j k)) :
    flat (M * N) = onCol (Nᵀ) * flat M := by
  ext i j
  simp [mul_apply, onCol_apply, Fintype.sum_prod_type, ite_mul]
  exact Finset.sum_congr rfl fun _ _ => h _ _ _

lemma flat_mul_map {S : Type*} [CommSemiring S] (f : S →+* R)
    (M N : BoxMat d S) :
    flat (M.map f * N.map f) = onCol (N.map f)ᵀ * flat (M.map f) :=
  flat_mul_of_commute _ _ fun _ _ _ => (Commute.all ..).map f

@[simp]
lemma flat_zero : flat (0 : BoxMat d R) = 0 := rfl

lemma flat_add (M N : BoxMat d R) : flat (M+N) = flat M + flat N := rfl

lemma flat_sum (s : Finset I) (f : I → BoxMat d R) :
    flat (∑ i ∈ s, f i) = ∑ i ∈ s, flat (f i) := by
  ext
  simp [Matrix.sum_apply]

/-- A row functional. -/
def covec (v : I → R) : Matrix Unit I R :=
  of fun _ i => v i

omit [Semiring R] in
@[simp]
lemma covec_apply (v : I → R) (j i) : covec v j i = v i := rfl

lemma covec_mul [Fintype I] (v w : I → R) :
    covec v * asCol w = knob (v ⬝ᵥ w) := by
  ext
  rw [knob_apply]
  rfl

lemma covec_flat (v : Axis d → R) (M : BoxMat d R) :
    covec v * flat M = knob (v ⬝ᵥ M.vec) :=
  covec_mul _ _

end OpMat
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
