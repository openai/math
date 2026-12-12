module

public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import Mathlib.Topology.Instances.Matrix

/-! # More lemmas for matrices on ℤ-graded groups -/

public section
namespace OAI.NumberTheory.Transcendence
open Matrix

variable {m n l R S : Type*} {d : m → ℤ} {e : n → ℤ} {f : l → ℤ} {a b : ℤ}
variable {M : Matrix m n R} {N : Matrix n l R}

theorem shiftPart_zero [Zero R] : shiftPart d e a (0 : Matrix m n R) = 0 :=
  ShiftHomog.zero.part_eq

theorem shiftPart_add [AddZeroClass R] (M M' : Matrix m n R) :
    shiftPart d e a (M+M') = shiftPart d e a M + shiftPart d e a M' := by
  ext i j
  simp only [shiftPart_apply, Matrix.add_apply]
  split
  · rfl
  · exact (add_zero _).symm

theorem shiftPart_sub [AddGroup R] (M M' : Matrix m n R) :
    shiftPart d e a (M-M') = shiftPart d e a M - shiftPart d e a M' := by
  ext i j
  simp only [shiftPart_apply, Matrix.sub_apply]
  split
  · rfl
  · exact (sub_self _).symm

section
variable [Zero R] [Zero S]

theorem shiftPart_map' (M : Matrix m n R) (g : R → S) (hg : g 0 = 0) :
    shiftPart d e a (M.map g) = (shiftPart d e a M).map g := by
  ext i j
  simp only [shiftPart_apply, map_apply, apply_ite g, hg]

variable {F : Type*} [FunLike F R S] [ZeroHomClass F R S]

theorem shiftPart_map (M : Matrix m n R) (g : F) :
    shiftPart d e a (M.map g) = (shiftPart d e a M).map g :=
  shiftPart_map' M g (map_zero g)

theorem ShiftGE.map (h : ShiftGE d e a M) (g : F) :
    ShiftGE d e a (M.map g) :=
  h.map' g (map_zero g)

theorem ShiftHomog.map (h : ShiftHomog d e a M) (g : F) :
    ShiftHomog d e a (M.map g) :=
  h.map' g (map_zero g)

end

theorem shiftPart_smul [Zero R] [SMulZeroClass S R] (s : S) (M : Matrix m n R) :
    shiftPart d e a (s • M) = s • shiftPart d e a M :=
  shiftPart_map' M (s • ·) (smul_zero s)

theorem continuous_shiftPart [Zero R] [TopologicalSpace R] :
    Continuous (shiftPart (R := R) d e a) := by
  refine continuous_matrix fun i j => ?_
  simp only [shiftPart_apply]
  by_cases h : d i - e j = a
  · simpa only [ite_eq_left h] using (continuous_id' (X := Matrix m n R)).matrix_elem i j
  · simp only [ite_eq_right h]; exact continuous_const

section
variable [Fintype n] [NonUnitalNonAssocSemiring R]

theorem ShiftGE.part_mul_zero (h : ShiftGE d e a M) (h' : ShiftGE e f 0 N) :
    shiftPart d f a (M*N) = shiftPart d e a M * shiftPart e f 0 N := by
  have := h.part_mul h'
  rwa [add_zero] at this

theorem ShiftGE.part_zero_mul (h : ShiftGE d e 0 M) (h' : ShiftGE e f b N) :
    shiftPart d f b (M*N) = shiftPart d e 0 M * shiftPart e f b N := by
  have := h.part_mul h'
  rwa [zero_add] at this

theorem ShiftHomog.part_mul_left (h : ShiftHomog d e 0 M) (N : Matrix n l R) :
    shiftPart d f b (M*N) = M * shiftPart e f b N := by
  ext i j
  simp only [shiftPart_apply, Matrix.mul_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases heq : d i = e k
  · rw [heq, mul_ite_zero]
  · rw [h (sub_ne_zero.mpr heq)]
    simp

theorem ShiftHomog.part_mul_right (h : ShiftHomog e f 0 N) (M : Matrix m n R) :
    shiftPart d f a (M*N) = shiftPart d e a M * N := by
  ext i j
  simp only [shiftPart_apply, Matrix.mul_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases heq : e k = f j
  · rw [heq, ite_zero_mul]
  · rw [h (sub_ne_zero.mpr heq)]
    simp

end

variable [Fintype m] [DecidableEq m] [CommRing R] {P : Matrix m m R}

theorem ShiftGE.unit_grade (h : ShiftGE d d 0 P) (hP : IsUnit P) :
    IsUnit (shiftPart d d 0 P) := by
  obtain ⟨u, rfl⟩ := hP
  refine .of_mul_eq_one (shiftPart d d 0 u⁻¹.val) ?_
  rw [← h.part_mul_zero h.inv, Units.mul_inv, shiftPart_zero_one]

theorem ShiftGE.unit_of_unip (h : ShiftGE d d 0 P) (he : shiftPart d d 0 P = 1) :
    IsUnit P := by
  have := h.sub_part
  rw [he, zero_add] at this
  simpa using this.isNilpotent.isUnit_one_add

end OAI.NumberTheory.Transcendence
