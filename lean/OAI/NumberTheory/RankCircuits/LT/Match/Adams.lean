module
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

universe u v

section
variable {R : Type u} [Ring R] {S : Type v} [Ring S]

/-- Trace of a power given trace and determinant.
Also used formally in noncommutative rings (Hecke algebras). -/
def adams : ℕ → R → R → R
  | 0, _, _ => 2
  | 1, x, _ => x
  | n+2, x, z => x * adams (n+1) x z - z * adams n x z

variable (n : ℕ) (x z : R)

@[simp] theorem adams_zero : adams 0 x z = 2 := adams.eq_1 ..
@[simp] theorem adams_one : adams 1 x z = x := adams.eq_2 ..
theorem adams_add_two :
    adams (n+2) x z = x * adams (n+1) x z - z * adams n x z := adams.eq_3 ..

theorem adams_two : adams 2 x z = x*x - z*2 := by rw [adams_add_two]; simp

theorem map_adams {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    f (adams n x z) = adams n (f x) (f z) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [adams_zero, map_ofNat]
  | one => simp
  | more n h h' => simp only [adams_add_two, map_sub, map_mul, h, h']

theorem _root_.Commute.adams_right (n : ℕ) {a x z : R} (hx : Commute a x) (hz : Commute a z) :
    Commute a (adams n x z) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [adams_zero]; exact .ofNat_right ..
  | one => simpa
  | more n h h' => rw [adams_add_two]; exact (hx.mul_right h').sub_right (hz.mul_right h)
end

section
variable {R : Type u} [CommRing R]

theorem adams_roots (n : ℕ) (a b : R) : adams n (a+b) (a*b) = a^n + b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [one_add_one_eq_two]
  | one => simp
  | more n h h' =>
    rw [adams_add_two, h, h']
    ring

theorem adams_scale (n : ℕ) (r x z : R) :
    adams n (r*x) (r^2*z) = r^n * adams n x z := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h h' =>
    rw [adams_add_two, h, h', adams_add_two]
    ring

theorem adams_stride (x z : R) (k n : ℕ) :
    adams (k+n+n) x z = adams n x z * adams (k+n) x z - z^n * adams k x z := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp; ring
  | one => simpa using adams_add_two k x z
  | more n h h' =>
    calc
      _ = x * adams (k+1+(n+1)+(n+1)) x z - z * adams (k+2+n+n) x z := by
        rw [show k+(n+2)+(n+2)=k+2+n+n+2 by omega, adams_add_two,
          show k+1+(n+1)+(n+1)=k+2+n+n+1 by omega]
      _ = _ := by
        rw [h', h, show k+1+(n+1)=k+(n+2) by omega, show k+2+n=k+(n+2) by omega,
          adams_add_two k, adams_add_two n]
        ring

theorem adams_mul (m n : ℕ) (x z : R) :
    adams (m*n) x z = adams n (adams m x z) (z^m) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h h' =>
    rw [adams_add_two n, show m*(n+2)=m*n+m+m by ring, adams_stride, h,
      show m*n+m=m*(n+1) by ring, h']
end
