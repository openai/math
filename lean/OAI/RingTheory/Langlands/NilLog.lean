module

public import OAI.RingTheory.Langlands.LogBasic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Logarithm on one plus nilpotents
-/

public noncomputable section

namespace OAI.RingTheory.Langlands

open Polynomial

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Logarithm on `1 + nilpotent`, with no topology required. -/
def nilLog (a : A) : A :=
  ∑ i ∈ Finset.range (nilpotencyClass (1 - a)), pLogTerm a i

lemma nilLog_eq {a : A} {n : ℕ} (h : (1 - a)^n = 0) :
    nilLog a = ∑ i ∈ Finset.range n, pLogTerm a i := by
  have he := pow_nilpotencyClass (show IsNilpotent (1 - a) from ⟨_, h⟩)
  have le : nilpotencyClass (1 - a) ≤ n := Nat.sInf_le h
  apply Finset.sum_subset (Finset.range_mono le)
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  rw [pLogTerm, pow_eq_zero_of_le (hi.trans (Nat.le_succ _)) he, mul_zero, neg_zero]

@[simp] lemma nilLog_one : nilLog (1 : A) = 0 := by
  simp [nilLog, pLogTerm]

variable (K : Type*) [Field K] [CharZero K] [Algebra K A]
include K

lemma map_nilLog {a : A} (ha : IsNilpotent (1 - a))
    {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F) :
    f (nilLog a) = nilLog (f a) := by
  obtain ⟨n, hn⟩ := ha
  have h' : (1 - f a)^n = 0 := by rw [← map_one f, ← map_sub, ← map_pow, hn, map_zero]
  rw [nilLog_eq hn, nilLog_eq h', map_sum]
  exact Finset.sum_congr rfl fun i _ => map_pLogTerm f _ _
    (isUnit_natCast_of_algebra K _ (Nat.succ_ne_zero i))

private lemma derivative_term (p : A[X]) (n : ℕ) :
    derivative (pLogTerm p n) = (1 - p)^n * derivative p := by
  have hu := isUnit_natCast_of_algebra (A := A) K _ (Nat.succ_ne_zero n)
  rw [pLogTerm, ← map_natCast (C (R := A)), ← map_ring_inverse _ hu, map_neg,
    derivative_C_mul, derivative_pow_succ, ← Nat.cast_add_one, ← mul_assoc, ← mul_assoc,
    ← C_mul, Ring.inverse_mul_cancel _ hu, C_1, one_mul, map_sub, derivative_one,
    zero_sub, mul_neg, neg_neg]

lemma derivative_nilLog {p : A[X]} (hp : IsNilpotent (1 - p)) :
    derivative (nilLog p) * p = derivative p := by
  obtain ⟨n, hn⟩ := hp
  rw [nilLog_eq hn, map_sum]
  simp_rw [derivative_term K]
  have h := geom_sum_mul_neg (1 - p) n
  rw [hn, sub_zero, sub_sub_cancel] at h
  rw [← Finset.sum_mul, mul_right_comm, h, one_mul]

omit K in
lemma nil_mul {a b : A} (ha : IsNilpotent (1 - a)) (hb : IsNilpotent (1 - b)) :
    IsNilpotent (1 - a*b) := by
  rw [show 1 - a*b = (1 - a) + a * (1 - b) by rw [mul_sub, mul_one, ← add_sub_assoc,
    sub_add_cancel]]
  exact (Commute.all ..).isNilpotent_add ha ((Commute.all ..).isNilpotent_mul_left hb)

private lemma poly_nilLog_mul {p q : A[X]}
    (hp : IsNilpotent (1 - p)) (hq : IsNilpotent (1 - q))
    (hp' : evalRingHom 0 p = 1) (hq' : evalRingHom 0 q = 1) :
    nilLog (p * q) = nilLog p + nilLog q := by
  let hpq := nil_mul hp hq
  have h : derivative (nilLog (p*q) - (nilLog p + nilLog q)) = 0 := by
    rw [map_sub, map_add, sub_eq_zero]
    have u := hpq.isUnit_one_sub
    rw [sub_sub_cancel] at u
    apply u.mul_left_inj.mp
    rw [derivative_nilLog K hpq, derivative_mul, add_mul, ← mul_assoc,
      derivative_nilLog K hp, mul_left_comm _ p q, derivative_nilLog K hq]
  have e : evalRingHom 0 (nilLog (p*q) - (nilLog p + nilLog q)) = 0 := by
    rw [map_sub, map_add, map_nilLog K hpq, map_nilLog K hp, map_nilLog K hq,
      map_mul, hp', hq', mul_one, nilLog_one, add_zero, sub_self]
  have : IsAddTorsionFree A := by
    constructor
    intro n hn x y h
    simp only [nsmul_eq_mul] at h
    exact (isUnit_natCast_of_algebra K _ hn).mul_right_inj.mp h
  rw [← sub_eq_zero, eq_C_of_derivative_eq_zero h, coeff_zero_eq_eval_zero]
  exact (congrArg C e).trans (map_zero _)

lemma nilLog_mul {a b : A} (ha : IsNilpotent (1 - a)) (hb : IsNilpotent (1 - b)) :
    nilLog (a * b) = nilLog a + nilLog b := by
  let P (x : A) := 1 - C (1 - x) * X
  have h x (hx : IsNilpotent (1 - x)) : IsNilpotent (1 - P x) := by
    rw [sub_sub_cancel]
    exact (Commute.all ..).isNilpotent_mul_right (hx.map C)
  have h0 x : evalRingHom 0 (P x) = 1 := by simp [P]
  have h1 x : evalRingHom 1 (P x) = x := by simp [P]
  have e := congrArg (evalRingHom 1) (poly_nilLog_mul K (h a ha) (h b hb) (h0 _) (h0 _))
  rwa [map_nilLog K (nil_mul (h a ha) (h b hb)), map_mul, map_add,
    map_nilLog K (h a ha), map_nilLog K (h b hb), h1, h1] at e

end OAI.RingTheory.Langlands
