module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Periodic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PBC

open Finset Polynomial

@[ext]
structure Kummer (p : ℕ) (R : Type*) [CommRing R] where
  ζ : R
  root : ∑ i ∈ range p, ζ ^ i = 0

namespace Kummer

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

variable (K : Kummer p R)

def map (f : R →+* S) : Kummer p S :=
  ⟨f K.ζ, by simpa using congrArg f K.root⟩

@[simp] theorem ζ_map (f : R →+* S) : (K.map f).ζ = f K.ζ := rfl

theorem ζ_pow : K.ζ ^ p = 1 := by
  rw [← sub_eq_zero, ← mul_geom_sum, K.root, mul_zero]

theorem isUnit_ζ [NeZero p] : IsUnit K.ζ :=
  (isUnit_pow_iff (NeZero.ne p)).mp (K.ζ_pow ▸ isUnit_one)

def L : R := K.ζ - 1

theorem map_L (f : R →+* S) : f K.L = (K.map f).L := by simp [L]

/-- Interpolating from additive to multiplicative. -/
def dir (x : R) : R := 1 + K.L * x

@[simp] theorem dir_zero : K.dir 0 = 1 := by simp [dir]

@[simp] theorem dir_one : K.dir 1 = K.ζ := by simp [dir, L]

theorem map_dir (f : R →+* S) (x : R) :
    f (K.dir x) = (K.map f).dir (f x) := by simp [dir, map_L]

/-- Deformed addition. -/
def op (x y : R) : R := x + K.dir x * y

@[simp] theorem zero_op (x : R) : K.op 0 x = x := by simp [op]

@[simp] theorem op_zero (x : R) : K.op x 0 = x := by simp [op]

theorem dir_op (x y : R) : K.dir (K.op x y) = K.dir x * K.dir y := by
  unfold op dir
  ring

theorem op_comm (x y : R) : K.op x y = K.op y x := by
  unfold op dir
  ring

theorem op_assoc (x y z : R) : K.op (K.op x y) z = K.op x (K.op y z) := by
  unfold op dir
  ring

theorem cancel {x : R} (hx : IsUnit (K.dir x)) : Function.Injective (K.op x) :=
  fun _ _ eq => hx.mul_left_cancel (add_left_cancel eq)

theorem op_surjective {x : R} (hx : IsUnit (K.dir x)) : Function.Surjective (K.op x) := by
  intro y
  obtain ⟨z, hz⟩ := (hx.dvd : K.dir x ∣ y - x)
  exact ⟨z, by rw [op, ← hz, add_sub_cancel]⟩

theorem map_op (f : R →+* S) (x y : R) :
    f (K.op x y) = (K.map f).op (f x) (f y) := by simp [op, map_dir]

/-- `n`-fold deformed sum of `1`. -/
def step (n : ℕ) : R := ∑ i ∈ range n, K.ζ ^ i

@[simp] theorem dir_step (n : ℕ) : K.dir (K.step n) = K.ζ ^ n := by
  rw [dir, L, step, mul_geom_sum, add_sub_cancel]

theorem step_add (m n : ℕ) : K.step (m + n) = K.op (K.step m) (K.step n) := by
  rw [op, dir_step]
  simp [step, sum_range_add, pow_add, mul_sum]

/-- Enumerate the kernel. -/
def e (i : ZMod p) : R := K.step i.val

theorem map_e (f : R →+* S) (i : ZMod p) : f (K.e i) = (K.map f).e i := by
  simp [e, step]

theorem e_natCast (n : ℕ) : K.e n = K.step n := by
  have per : Function.Periodic K.step p := by
    intro m
    rw [step_add, show K.step p = 0 from K.root, op_zero]
  rw [e, ZMod.val_natCast, per.map_mod_nat]

@[simp] theorem e_zero : K.e 0 = 0 := by simp [e, step]

@[simp] theorem e_one : K.e 1 = 1 := by simpa [step] using K.e_natCast 1

theorem dir_e_pow (i : ZMod p) : K.dir (K.e i) ^ p = 1 := by
  rw [e, dir_step, pow_right_comm, ζ_pow, one_pow]

theorem isUnit_dir_e [NeZero p] (i : ZMod p) : IsUnit (K.dir (K.e i)) := by
  rw [e, dir_step]
  exact K.isUnit_ζ.pow _

theorem e_add [NeZero p] (i j : ZMod p) : K.e (i + j) = K.op (K.e i) (K.e j) := by
  rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j,
    ← Nat.cast_add, e_natCast, e_natCast, e_natCast, step_add]

theorem dvd_e_mul [NeZero p] (i j : ZMod p) : K.e i ∣ K.e (i * j) := by
  rw [← ZMod.natCast_zmod_val j]
  induction j.val with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, e_add, op]
    exact dvd_add ih (dvd_mul_left ..)

variable [Fact p.Prime]

theorem isUnit_e {i : ZMod p} (hi : i ≠ 0) : IsUnit (K.e i) := by
  rw [isUnit_iff_dvd_one]
  simpa only [mul_inv_cancel₀ hi, e_one] using K.dvd_e_mul i i⁻¹

theorem isUnit_e_sub {i j : ZMod p} (hne : i ≠ j) : IsUnit (K.e i - K.e j) := by
  rw [← add_sub_cancel j i, e_add, op, add_sub_cancel_left]
  exact (K.isUnit_dir_e j).mul (K.isUnit_e (sub_ne_zero.mpr hne))

theorem e_injective [Nontrivial R] : Function.Injective K.e := by
  intro i j h
  by_contra ne
  exact (K.isUnit_e_sub ne).ne_zero (sub_eq_zero.mpr h)

/-- Deformed $p$-th power polynomial. -/
def poly : R[X] := ∏ i, (X - C (K.e i))

theorem monic : K.poly.Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

@[simp] theorem natDegree_poly [Nontrivial R] : K.poly.natDegree = p := by
  rw [poly, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp [ZMod.card]

theorem map_poly (f : R →+* S) : K.poly.map f = (K.map f).poly := by
  simp [poly, Polynomial.map_prod]
  simp only [map_e]

/-- Deformed $p$-th power operation. -/
def P (x : R) : R := K.poly.eval x

theorem P_eq (x : R) : K.P x = ∏ i, (x - K.e i) := by simp [P, poly, eval_prod]

theorem map_P (f : R →+* S) (x : R) : f (K.P x) = (K.map f).P (f x) := by
  simp [P_eq, map_e]

@[simp] theorem P_e (i : ZMod p) : K.P (K.e i) = 0 := by
  rw [P_eq]
  exact prod_eq_zero (mem_univ i) (sub_self _)

@[simp] theorem P_zero : K.P 0 = 0 := by simpa using K.P_e 0

@[simp] theorem P_one : K.P 1 = 0 := by simpa using K.P_e 1

theorem P_eq_zero_iff [NoZeroDivisors R] (x : R) :
    K.P x = 0 ↔ ∃ i, x = K.e i := by
  nontriviality R
  simp [P_eq, prod_eq_zero_iff, sub_eq_zero]

theorem isUnit_coeff_one : IsUnit (K.poly.coeff 1) := by
  classical
  rw [poly, ← mul_prod_erase _ _ (mem_univ 0), e_zero, map_zero, sub_zero,
    coeff_X_mul _ 0, coeff_zero_eq_eval_zero, eval_prod, IsUnit.prod_iff]
  intro i hi
  rw [eval_sub, eval_X, eval_C, zero_sub]
  exact (K.isUnit_e (mem_erase.mp hi).1).neg

/-! ### Interpolation -/

theorem poly_dvd {q : R[X]} (hq : ∀ i, q.eval (K.e i) = 0) : K.poly ∣ q :=
  Fintype.prod_dvd_of_coprime
    (fun _ _ hne => isCoprime_X_sub_C_of_isUnit_sub (K.isUnit_e_sub hne))
    (fun i => dvd_iff_isRoot.mpr (hq i))

/-- Interpolation in degree ≤ p at the separated values e(i). -/
theorem eq_of_eval_e_zero {q : R[X]} (hq : ∀ i, q.eval (K.e i) = 0)
    (hd : q.natDegree ≤ p) : q = C (q.coeff p) * K.poly := by
  nontriviality R
  have eqn := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le K.monic
    (K.poly_dvd hq) (by simpa using hd)
  have : q.coeff p = q.leadingCoeff := by
    calc
      _ = (C q.leadingCoeff * K.poly).coeff p := congrArg (fun f => f.coeff p) eqn
      _ = _ := by
        rw [coeff_C_mul, show K.poly.coeff p = 1 by simpa using K.monic.coeff_natDegree,
          mul_one]
  rwa [this]

private theorem interpolation (m : R) (b : ZMod p → R) (y : R)
    (h : ∀ j, ∏ i, (m * K.e j + b i) = y) (x : R) :
    ∏ i, (m * x + b i) = y + m ^ p * K.P x := by
  let l i : R[X] := C m * X + C (b i)
  let q := (∏ i, l i) - C y
  have he (z : R) : q.eval z = (∏ i, (m * z + b i)) - y := by
    simp [q, l, eval_prod]
  have hd : q.natDegree ≤ p := by
    refine (natDegree_sub_le ..).trans (max_le ?_ (by simp))
    calc
      _ ≤ ∑ i, (l i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : ZMod p, 1 := sum_le_sum (fun _ _ => natDegree_linear_le)
      _ = _ := by simp [ZMod.card]
  have hc : q.coeff p = m ^ p := by
    rw [coeff_sub, coeff_C, ite_eq_right (NeZero.ne p), sub_zero]
    simpa [l, coeff_C_mul_X, coeff_C, ZMod.card] using
      coeff_prod_of_natDegree_le univ l 1 (fun _ _ => natDegree_linear_le)
  rw [← sub_eq_iff_eq_add', ← he, K.eq_of_eval_e_zero (fun i => by rw [he, h, sub_self]) hd,
    hc, eval_mul, eval_C, P]

/-! ### Power and translation laws -/

/-- Power law. -/
theorem dir_pow (x : R) : K.dir x ^ p = 1 + K.L ^ p * K.P x := by
  have aux (z : R) : ∏ _ : ZMod p, (K.L * z + 1) = K.dir z ^ p := by
    simp [ZMod.card, dir, add_comm]
  simpa only [aux] using K.interpolation K.L (fun _ => 1) 1
    (fun j => by rw [aux, dir_e_pow]) x

private theorem translation (x y : R)
    (h : ∀ i, K.P (K.op x (K.e i)) = y) (z : R) :
    K.P (K.op x z) = y + K.dir x ^ p * K.P z := by
  have aux (w : R) :
      ∏ i, (K.dir x * w + (x - K.e i)) = K.P (K.op x w) := by
    rw [P_eq, op]
    simp only [← add_sub_assoc, add_comm x]
  simpa only [aux] using K.interpolation (K.dir x) (fun i => x - K.e i) y
    (fun i => by rw [aux, h]) z

@[simp] theorem P_op_e (x : R) (i : ZMod p) : K.P (K.op x (K.e i)) = K.P x := by
  rw [op_comm, K.translation _ 0 (fun j => by rw [← e_add, P_e]),
    dir_e_pow, one_mul, zero_add]

/-- Translation law. -/
theorem P_op (x y : R) : K.P (K.op x y) = K.P x + K.dir x ^ p * K.P y :=
  K.translation x _ (K.P_op_e x) y

theorem isUnit_dir_iff (x : R) : IsUnit (K.dir x) ↔ IsUnit (1 + K.L ^ p * K.P x) := by
  rw [← dir_pow, isUnit_pow_iff (NeZero.ne p)]

theorem isUnit_dir {x : R} (hx : K.P x = 0) : IsUnit (K.dir x) := by
  rw [isUnit_dir_iff, hx, mul_zero, add_zero]
  exact isUnit_one

theorem fiber {x y : R} (hx : IsUnit (K.dir x)) (h : K.P x = K.P y) :
    ∃ z, K.P z = 0 ∧ K.op x z = y := by
  obtain ⟨z, rfl⟩ := K.op_surjective hx y
  refine ⟨z, (hx.pow p).mul_left_cancel ?_, rfl⟩
  rw [mul_zero, ← add_right_inj (K.P x), ← P_op, add_zero, ← h]

theorem fiber_field {F : Type*} [Field F] (k : Kummer p F) {x y : F}
    (h : k.P x = k.P y) : ∃ i, k.op x (k.e i) = y := by
  by_cases hx : k.dir x = 0
  · have hy : k.dir y = 0 := by
      apply (pow_eq_zero_iff (NeZero.ne p)).mp
      rw [dir_pow, ← h, ← dir_pow, hx, zero_pow (NeZero.ne p)]
    refine ⟨0, ?_⟩
    rw [e_zero, op_zero]
    calc
      x = k.op x y := by rw [op, hx, zero_mul, add_zero]
      _ = y := by rw [op_comm, op, hy, zero_mul, add_zero]
  · obtain ⟨z, hz, hz'⟩ := k.fiber (isUnit_iff_ne_zero.mpr hx) h
    obtain ⟨i, rfl⟩ := (k.P_eq_zero_iff z).mp hz
    exact ⟨i, hz'⟩

/-! ### Idempotents and transitions -/

theorem dvd_P (x : R) : x * (x - 1) ∣ K.P x := by
  have h : IsCoprime x (x - 1) := ⟨1, -1, by ring⟩
  apply h.mul_dvd
  · have : x - 0 ∣ K.P x - K.P 0 := sub_dvd_eval_sub x 0 _
    simpa using this
  · have : x - 1 ∣ K.P x - K.P 1 := sub_dvd_eval_sub x 1 _
    simpa using this

theorem P_idem {d : R} (hd : IsIdempotentElem d) : K.P d = 0 := by
  simpa [mul_sub, hd.eq] using K.dvd_P d

omit [Fact p.Prime] in
theorem op_mul_idem {d : R} (hd : IsIdempotentElem d) (x y : R) :
    K.op x y * d = K.op (x * d) (y * d) := by
  unfold op dir
  linear_combination - K.L * x * y * hd.eq

omit [Fact p.Prime] in
theorem isUnit_dir_mul_idem {d x : R} (hd : IsIdempotentElem d)
    (hx : IsUnit (K.dir x)) : IsUnit (K.dir (x * d)) := by
  have : K.dir x = K.dir (x * d) * K.dir (x * (1 - d)) := by
    unfold dir
    linear_combination K.L ^ 2 * x ^ 2 * hd.eq
  exact (IsUnit.mul_iff.mp (this ▸ hx)).1

/-- Alter `d` to have invertible direction, using the difference of $p$th powers. -/
private theorem isUnit_dir_sub {d r : R} (hr : r ^ p = K.P d) :
    IsUnit (K.dir (d - r)) := by
  have := sub_dvd_pow_sub_pow (K.dir d) (K.L * r) p
  rw [dir_pow, mul_pow, hr, add_sub_cancel_right] at this
  rwa [isUnit_iff_dvd_one, dir, mul_sub, ← add_sub_assoc]

/-- Interpolate between zero mod `y` and one mod `x` in the deformed group
whenever ordinary $p$th roots exist. First interpolate in the ring modulo
higher powers; then alter to get invertible direction.
-/
theorem transition {x y : R} (h : IsCoprime x y)
    (hs : Function.Surjective (fun z : R => z ^ p)) :
    ∃ u v, y ∣ u ∧ x ∣ v ∧ IsUnit (K.dir u) ∧ IsUnit (K.dir v) ∧ u = K.op 1 v := by
  obtain ⟨a, b, hab⟩ := h.pow (m := p) (n := p)
  let d := b * y ^ p
  have hyd : y ^ p ∣ d := dvd_mul_left ..
  have hxd : x ^ p ∣ d - 1 := by
    refine ⟨-a, ?_⟩
    unfold d
    linear_combination hab
  obtain ⟨c, hc⟩ := (mul_dvd_mul hyd hxd).trans (K.dvd_P d)
  obtain ⟨w, hw⟩ := hs c
  change w ^ p = c at hw
  let u := d - y * x * w
  have hu : IsUnit (K.dir u) := K.isUnit_dir_sub (by rw [mul_pow, mul_pow, hw, hc])
  have h1 : IsUnit (K.dir 1) := by simpa using K.isUnit_ζ
  obtain ⟨v, hv⟩ := K.op_surjective h1 u
  refine ⟨u, v, ?_, ?_, hu, ?_, hv.symm⟩
  · exact dvd_sub ((dvd_pow dvd_rfl (NeZero.ne p)).trans hyd)
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  · apply h1.dvd_mul_left.mp
    rw [← add_sub_cancel_left 1 (K.dir 1 * v), ← op, hv,
      show u - 1 = d - 1 - y * x * w from sub_right_comm ..]
    exact dvd_sub ((dvd_pow dvd_rfl (NeZero.ne p)).trans hxd)
      (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  · rw [← hv, dir_op] at hu
    exact (IsUnit.mul_iff.mp hu).2

end Kummer

end OAI.NumberTheory.Transcendence.Deep.PBC
