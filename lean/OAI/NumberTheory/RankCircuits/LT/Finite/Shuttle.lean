module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Spindle

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Threader

variable {R : Type*} [CommRing R] (s : R →+* R)
private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable (locality : ∀ x y : R, IsUnit (x + y) → IsUnit x ∨ IsUnit y)

include locality in
private theorem polar (A B : Mat R) (t : R) (h : IsUnit (A - t • B).det) :
    IsUnit A.det ∨ IsUnit B.det ∨ IsUnit (A+B).det := by
  have e : (A - t • B).det =
      (1 + t) * A.det + ((t^2 + t) * B.det + (-t) * (A+B).det) := by
    simp [Matrix.det_fin_two]
    ring
  rcases locality _ _ (e ▸ h) with a | a
  · exact .inl (IsUnit.mul_iff.mp a).2
  rcases locality _ _ a with b | b
  · exact .inr (.inl (IsUnit.mul_iff.mp b).2)
  · exact .inr (.inr (IsUnit.mul_iff.mp b).2)

private def sweep (m : ℕ) (X : ℕ → Mat R) (a : R) :=
  ∑ i ∈ Finset.range m, (s^i) a • X i

variable {d : ℕ}
variable (sep : ∀ i ∈ Set.Ioo 0 d, ∃ t, IsUnit (t - (s^i) t))

-- Successively eliminate the last coefficient. Polarization lets us
-- lift a unit-determinant witness after elimination to one before.
include sep locality in
private theorem hit (m : ℕ) (hm : 0 < m) (hmd : m ≤ d)
    (X : ℕ → Mat R) (hx : IsUnit (X 0).det) :
    ∃ a, IsUnit (sweep s m X a).det := by
  induction m generalizing X with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      exact ⟨1, by simpa [sweep]⟩
    have hm : 0 < m := Nat.pos_of_ne_zero h
    obtain ⟨t, ht⟩ := sep m ⟨hm, hmd⟩
    let r := (s^m) t
    let Y (i) := ((s^i) t - r) • X i
    obtain ⟨a, ha⟩ := ih hm (Nat.le_of_succ_le hmd) Y (by
      dsimp [Y]
      rw [Matrix.det_smul]
      exact (ht.pow _).mul hx)
    have e : sweep s (m+1) X (a*t) - r • sweep s (m+1) X a = sweep s m Y a := by
      have z : ∀ i, (s^i) (a*t) • X i - r • (s^i) a • X i = (s^i) a • Y i := by
        intro i
        dsimp only [Y]
        rw [map_mul, smul_comm r, sub_smul, smul_sub, mul_smul]
      unfold sweep
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      simp only [z, Finset.sum_range_succ]
      simp [Y, r]
    rw [← e] at ha
    rcases polar locality _ _ _ ha with h | h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨a*t+a, by simpa only [sweep, map_add, add_smul, Finset.sum_add_distrib]⟩

private def traceMat (d : ℕ) (x : GL2 R) :=
  sweep s d (fun i => GL2.mat (bfold (GL2.map s) i x))

-- Weighted trace solves the Lang equation.
private theorem solve (cyc : ∀ a, (s^d) a = a) (x : GL2 R)
    (hx : bfold (GL2.map s) d x = 1) (a : R) :
    GL2.mat x * s.mapMatrix (traceMat s d x a) = traceMat s d x a := by
  let T (i : ℕ) := (s^i) a • GL2.mat (bfold (GL2.map s) i x)
  have shift (i) : GL2.mat x * s.mapMatrix (T i) = T (i+1) := by
    dsimp only [T]
    rw [pow_succ', bfold_succ', bfold_map_self, map_mul, GL2.mat_map,
      RingHom.mapMatrix_apply, Matrix.map_smulₛₗ _ s _ (fun _ => map_mul s _ _), mul_smul_comm]
    rfl
  have wrap : T d = T 0 := by dsimp only [T]; rw [cyc, hx, bfold_zero, pow_zero]; rfl
  change GL2.mat x * s.mapMatrix (∑ i ∈ Finset.range d, T i) = ∑ i ∈ Finset.range d, T i
  rw [map_sum, Finset.mul_sum]
  simp only [shift]
  apply add_right_cancel (b := T 0)
  rw [← Finset.sum_range_succ', Finset.sum_range_succ, wrap]

include locality sep in
theorem shuttle (dpos : 0 < d) (cyc : ∀ a, (s^d) a = a)
    (bij : Function.Bijective (GL2.map s)) :
    Shuttle (GL2.map s) d := by
  intro X nat norm
  let T x := traceMat s d (X x)
  let a x := Classical.epsilon (fun t => IsUnit (T x t).det)
  have det (x) : IsUnit (T x (a x)).det := Classical.epsilon_spec
    (hit s locality sep d dpos le_rfl (fun i => GL2.mat (bfold (GL2.map s) i (X x)))
      (by simp [bfold_zero]))
  let Y x := GL2.ofGL ((Matrix.isUnit_iff_isUnit_det _).mpr (det x)).unit
  have out (x) : GL2.mat (Y x) = T x (a x) := GL2.mat_ofGL _
  have sol (x) : X x * GL2.map s (Y x) = Y x := by
    apply GL2.mat_injective
    rw [map_mul, GL2.mat_map, out]
    exact solve s cyc (X x) (norm x) (a x)

  refine ⟨Y, ?_, sol⟩
  intro x y w hw
  have inter (t) : GL2.mat w * T x t = T y t * GL2.mat w := by
    unfold T traceMat sweep
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    rw [((nat.fold bij i x y w hw).map GL2.mat).eq]
  have dets (t) : (T x t).det = (T y t).det := by
    have z := congrArg Matrix.det (inter t)
    rw [Matrix.det_mul, Matrix.det_mul, GL2.det_mat, mul_comm _ (T x t).det] at z
    exact (GL2.det w).isUnit.mul_right_cancel z
  have same : a x = a y := by dsimp only [a]; simp only [dets]
  apply GL2.mat_injective
  rw [map_mul, map_mul, out, out, same]
  exact inter _

/-- Uniform upstairs and downstairs elements can be coupled so the
cyclic norm upstairs and ordinary element downstairs agree on trace and
determinant. -/
theorem loom [Finite R] (dpos : 0 < d) (cyc : ∀ a, s^[d] a = a)
    (locality : ∀ x y : R, IsUnit (x + y) → IsUnit x ∨ IsUnit y)
    (sep : ∀ i ∈ Set.Ioo 0 d, ∃ t, IsUnit (t - s^[i] t)) :
    ∃ π : Equiv.Perm (spool (GL2.map s) × GL2 R), ∀ x,
      traceDet (bfold (GL2.map s) d (π x).2) = traceDet x.1.val := by
  have loop := iterate_glmap_fixed s cyc
  have inj : Function.Injective (GL2.map s) := by
    intro x y h
    rw [← loop x, ← loop y, ← Nat.succ_pred_eq_of_pos dpos,
      Function.iterate_succ_apply, Function.iterate_succ_apply, h]
  have bij := (Finite.injective_iff_bijective).mp inj
  have got := shuttle s locality (d := d) (by simpa only [RingHom.coe_pow]) dpos
    (by simpa [RingHom.coe_pow]) bij
  obtain ⟨π,hπ⟩ := spindle _ bij loop got
  exact ⟨π, fun x => by rw [hπ, traceDet_conj]⟩

end Threader

end OAI.NumberTheory.RankCircuits.LT
