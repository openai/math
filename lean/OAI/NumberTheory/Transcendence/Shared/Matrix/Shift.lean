module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Matrices on ℤ-graded groups

`ShiftGE d e k M` means supported in shifts ≥ k from columns of degree `e` to rows
of degree `d`; square at k=0 is Mathlib BlockTriangular (degree order dual).
`ShiftHomog` means supported in shift exactly k.
`shiftPart` projects to this shift. `TriDeg d x M` is used in mixed Tate theory:
shift ≥ 0 with diagonal action by x^degree.
-/

@[expose] public section

open Matrix

namespace OAI.NumberTheory.Transcendence

variable {m n l R S : Type*} {d : m → ℤ} {e : n → ℤ} {f : l → ℤ} {a b : ℤ}
variable {M : Matrix m n R} {N : Matrix n l R}

def ShiftGE [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j < a → M i j = 0

def ShiftHomog [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j ≠ a → M i j = 0

def shiftPart [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Matrix m n R :=
  .of fun i j => if d i - e j = a then M i j else 0


theorem ShiftHomog.ge [Zero R] (h : ShiftHomog d e a M) : ShiftGE d e a M :=
  fun _ _ hij => h hij.ne

theorem ShiftGE.down [Zero R] (h : ShiftGE d e a M) (hle : b ≤ a) :
    ShiftGE d e b M := fun _ _ hij => h (hij.trans_le hle)


namespace ShiftGE

protected theorem zero [Zero R] : ShiftGE d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl

theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]

theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]

theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftGE d e a M) (s : S) : ShiftGE d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]

theorem map' [Zero R] [Zero S] (h : ShiftGE d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftGE d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]


theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    ShiftGE d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k < a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]

protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f 0 N) :
    ShiftGE d f a (M*N) := add_zero a ▸ h.mul h'

protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e 0 M) (h' : ShiftGE e f b N) :
    ShiftGE d f b (M*N) := zero_add b ▸ h.mul h'

end ShiftGE

namespace ShiftHomog

protected theorem zero [Zero R] : ShiftHomog d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl

theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]

theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]

theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftHomog d e a M) (s : S) : ShiftHomog d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]

theorem map' [Zero R] [Zero S] (h : ShiftHomog d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftHomog d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]


theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k ≠ a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]

protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f 0 N) :
    ShiftHomog d f a (M*N) := add_zero a ▸ h.mul h'

protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e 0 M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f b (M*N) := zero_add b ▸ h.mul h'

end ShiftHomog

theorem shiftPart_apply [Zero R] (i) (j) :
    shiftPart d e a M i j = if d i - e j = a then M i j else 0 := rfl

theorem shiftHomog_shiftPart [Zero R] :
    ShiftHomog d e a (shiftPart d e a M) := by
  intro i j hij
  rw [shiftPart_apply, ite_eq_right hij]

theorem ShiftHomog.part_eq [Zero R] (h : ShiftHomog d e a M) :
    shiftPart d e a M = M := by
  ext i j
  rw [shiftPart_apply]
  split
  · rfl
  · exact (h ‹_›).symm

theorem ShiftGE.of_part_zero [Zero R] (h : ShiftGE d e a M)
    (hz : shiftPart d e a M = 0) : ShiftGE d e (a+1) M := by
  intro i j hij
  rcases (Int.lt_add_one_iff.mp hij).eq_or_lt with eq|lt'
  · simpa only [shiftPart_apply, ite_eq_left eq, Matrix.zero_apply] using congr($hz i j)
  · exact h lt'

theorem ShiftGE.sub_part [AddGroup R] (h : ShiftGE d e a M) :
    ShiftGE d e (a+1) (M - shiftPart d e a M) :=
  (h.sub shiftHomog_shiftPart.ge).of_part_zero <| by
    ext i j
    simp only [shiftPart_apply, Matrix.sub_apply, Matrix.zero_apply]
    split <;> simp

theorem ShiftGE.part_zero [Zero R] (h : ShiftGE d e b M) (hab : a < b) :
    shiftPart d e a M = 0 := by
  ext i j
  rw [shiftPart_apply]
  split
  · exact h (by omega)
  · rfl


theorem ShiftGE.part_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    shiftPart d f (a+b) (M*N) = shiftPart d e a M * shiftPart e f b N := by
  ext i j
  rw [shiftPart_apply]
  split
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [shiftPart_apply, shiftPart_apply]
    rcases lt_trichotomy (d i - e k) a with hlt|heq|hgt
    · rw [ite_eq_right hlt.ne, h hlt, zero_mul, zero_mul]
    · rw [ite_eq_left heq, ite_eq_left (by omega)]
    · rw [ite_eq_right hgt.ne', h' (i := k) (j := j) (by omega), mul_zero, zero_mul]
  · exact ((shiftHomog_shiftPart.mul shiftHomog_shiftPart) ‹_›).symm

protected theorem ShiftHomog.diagonal [DecidableEq m] [Zero R] (d : m → ℤ) (v : m → R) :
    ShiftHomog d d 0 (diagonal v) :=
  fun i j hij => diagonal_apply_ne _ (by rintro rfl; simp at hij)

protected theorem ShiftHomog.one [DecidableEq m] [Zero R] [One R] :
    ShiftHomog d d 0 (1 : Matrix m m R) :=
  ShiftHomog.diagonal _ _

protected theorem ShiftGE.one [DecidableEq m] [Zero R] [One R] :
    ShiftGE d d 0 (1 : Matrix m m R) := ShiftHomog.one.ge

@[simp]
theorem shiftPart_zero_one [DecidableEq m] [Zero R] [One R] :
    shiftPart d d 0 (1 : Matrix m m R) = 1 := ShiftHomog.one.part_eq

section

variable [DecidableEq m] [Fintype m] {A : Matrix m m R}

theorem ShiftGE.pow [Semiring R] (h : ShiftGE d d a A) (k : ℕ) :
    ShiftGE d d (k * a) (A ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact .one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem ShiftGE.isNilpotent [Semiring R] (h : ShiftGE d d 1 A) :
    IsNilpotent A := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun ij : m × m => d ij.1 - d ij.2)).bddAbove
  refine ⟨b.toNat + 1, ?_⟩
  ext i j
  exact h.pow _ (lt_of_le_of_lt (hb (Set.mem_range_self (i,j))) (by simp; omega))

end

theorem shiftGE_zero_iff [Zero R] (A : Matrix m m R) :
    ShiftGE d d 0 A ↔ A.BlockTriangular (fun i => OrderDual.toDual (d i)) := by
  constructor
  · exact fun h i j hij => h (sub_neg.mpr hij)
  · exact fun h i j hij => h (show d i < d j from sub_neg.mp hij)

protected theorem ShiftGE.inv [DecidableEq m] [Fintype m] [CommRing R] {A : GL m R}
    (h : ShiftGE d d 0 A.val) : ShiftGE d d 0 (A⁻¹).val := by
  let := A.invertible
  rw [Matrix.GeneralLinearGroup.coe_inv, shiftGE_zero_iff]
  exact blockTriangular_inv_of_blockTriangular ((shiftGE_zero_iff _).mp h)

/-- Degree cocharacter on a ℤ-graded free module. -/
def gradeUnit [DecidableEq m] [Fintype m] [CommRing R]
    (d : m → ℤ) : Rˣ →* GL m R where
  toFun x :=
    { val := diagonal (fun i => (x ^ d i).val)
      inv := diagonal (fun i => ((x ^ d i)⁻¹).val)
      val_inv := by rw [diagonal_mul_diagonal]; simp
      inv_val := by rw [diagonal_mul_diagonal]; simp }
  map_one' := by
    apply Units.ext
    change diagonal _ = 1
    simp
  map_mul' x y := by
    apply Units.ext
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    simp [mul_zpow]

theorem gradeUnit_val [DecidableEq m] [Fintype m] [CommRing R]
    (x : Rˣ) : (gradeUnit d x).val = diagonal (fun i => (x ^ d i).val) := rfl

/-- Degree-filtered with diagonal action x^degree. -/
def TriDeg [DecidableEq m] [Field R]
    (d : m → ℤ) (x : R) (A : Matrix m m R) : Prop :=
  ∀ i j, d i ≤ d j → A i j = if i = j then x ^ d i else 0

namespace TriDeg

variable [DecidableEq m] [Field R] {A B : Matrix m m R} {x y : R}

theorem ge (h : TriDeg d x A) : ShiftGE d d 0 A := by
  intro i j hij
  rw [h i j (by omega), ite_eq_right]
  rintro rfl
  omega

theorem part (h : TriDeg d x A) :
    shiftPart d d 0 A = diagonal (fun i => x ^ d i) := by
  ext i j
  rw [shiftPart_apply, diagonal_apply]
  split
  · exact h i j (by omega)
  · rw [ite_eq_right]; rintro rfl; omega

theorem mk (h : ShiftGE d d 0 A)
    (p : shiftPart d d 0 A = diagonal (fun i => x ^ d i)) : TriDeg d x A := by
  intro i j hij
  rcases hij.eq_or_lt with hij|hij
  · simpa only [shiftPart_apply, ite_eq_left (sub_eq_zero.mpr hij), diagonal_apply] using
      congr($p i j)
  · rw [ite_eq_right (ne_of_apply_ne _ hij.ne)]
    exact h (sub_neg.mpr hij)

theorem map [Field S] (h : TriDeg d x A) (σ : R →+* S) :
    TriDeg d (σ x) (A.map σ) := by
  intro i j hij
  rw [Matrix.map_apply, h i j hij, apply_ite σ, map_zero, map_zpow₀]

protected theorem one : TriDeg d 1 (1 : Matrix m m R) :=
  fun i j _ => by simp [Matrix.one_apply]

protected theorem diagonal : TriDeg d x (diagonal (fun i => x ^ d i)) :=
  fun _ _ _ => diagonal_apply ..

theorem sub_one (h : TriDeg d 1 A) : ShiftGE d d 1 (A - 1) := by
  simpa [h.part] using h.ge.sub_part

variable [Fintype m]

theorem grade (x : Rˣ) : TriDeg d x.val (gradeUnit d x).val := by
  rw [gradeUnit_val]
  simp_rw [Units.val_zpow_eq_zpow_val]
  exact .diagonal

theorem part_val {x : Rˣ} (h : TriDeg d x.val A) :
    shiftPart d d 0 A = (gradeUnit d x).val := by
  rw [h.part, gradeUnit_val]
  simp

theorem mul (h : TriDeg d x A) (h' : TriDeg d y B) : TriDeg d (x*y) (A*B) := by
  refine mk (h.ge.mul_zero h'.ge) ?_
  have hp := h.ge.part_mul h'.ge
  rw [add_zero] at hp
  rw [hp, h.part, h'.part, diagonal_mul_diagonal]
  simp [mul_zpow]

theorem isNilpotent_sub_one (h : TriDeg d 1 A) : IsNilpotent (A - 1) :=
  h.sub_one.isNilpotent

theorem isUnit (h : TriDeg d x A) (hx : x ≠ 0) : IsUnit A := by
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A at h
  have hm := (grade u⁻¹).mul h
  rw [Units.inv_mul] at hm
  have hunit := hm.isNilpotent_sub_one.isUnit_one_add
  rw [add_sub_cancel] at hunit
  simpa using (gradeUnit d u⁻¹)⁻¹.isUnit.mul hunit

protected theorem inv {A : GL m R} (h : TriDeg d x A.val) (hx : x ≠ 0) :
    TriDeg d (x⁻¹) (A⁻¹).val := by
  refine mk h.ge.inv ?_
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A.val at h
  have hp := h.ge.part_mul h.ge.inv
  rw [add_zero, Units.mul_inv, shiftPart_zero_one, h.part_val] at hp
  have he := congrArg ((gradeUnit d u)⁻¹.val * ·) hp
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_one, ← map_inv] at he
  rw [← he, gradeUnit_val]
  simp [u]

end TriDeg

end OAI.NumberTheory.Transcendence
