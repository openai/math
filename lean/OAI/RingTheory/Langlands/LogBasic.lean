module

public import OAI.RingTheory.Langlands.LogDefs
public import Mathlib.Algebra.Algebra.Basic

/-!
# Naturality of the logarithmic series
-/

public noncomputable section

namespace OAI.RingTheory.Langlands

lemma map_ring_inverse {M N F : Type*} [MonoidWithZero M] [MonoidWithZero N]
    [FunLike F M N] [MonoidHomClass F M N] (f : F) {x : M} (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  apply (hx.map f).mul_right_inj.mp
  rw [← map_mul, Ring.mul_inverse_cancel _ hx, map_one, Ring.mul_inverse_cancel _ (hx.map f)]

variable {A B : Type*} [Ring A] [Ring B]

lemma pLogTerm_eq (K : Type*) [Field K] [Algebra K A] [CharZero K] (x : A) (n : ℕ) :
    pLogTerm x n = -(((n + 1 : ℕ) : K)⁻¹ • (1 - x) ^ (n + 1)) := by
  have hu : IsUnit ((n + 1 : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)).isUnit
  rw [pLogTerm, Algebra.smul_def, ← Ring.inverse_eq_inv,
    map_ring_inverse _ hu, map_natCast]

lemma isUnit_natCast_of_algebra (K : Type*) [Field K] [Algebra K A] [CharZero K]
    (n : ℕ) (hn : n ≠ 0) : IsUnit (n : A) := by
  have h : IsUnit (n : K) := (Nat.cast_ne_zero.mpr hn).isUnit
  simpa only [map_natCast] using h.map (algebraMap K A)

variable {F : Type*} [FunLike F A B] [RingHomClass F A B]

lemma map_pLogTerm (f : F) (x : A) (n : ℕ) (hu : IsUnit ((n + 1 : ℕ) : A)) :
    f (pLogTerm x n) = pLogTerm (f x) n := by
  rw [pLogTerm, map_neg, map_mul, map_pow, map_sub, map_one,
    map_ring_inverse f hu, map_natCast, pLogTerm]

variable [TopologicalSpace A] [TopologicalSpace B]

lemma map_hasSum_pLogTerm (f : F) (hf : Continuous f)
    (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A))
    {x y : A} (h : HasSum (pLogTerm x) y) :
    HasSum (pLogTerm (f x)) (f y) := by
  have he : f ∘ pLogTerm x = pLogTerm (f x) :=
    funext fun n ↦ map_pLogTerm f _ n (hu _ (Nat.succ_ne_zero _))
  rw [← he]
  exact h.map f hf

lemma map_pLog_of_summable [T2Space B] (f : F) (hf : Continuous f)
    (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A))
    {x : A} (h : Summable (pLogTerm x)) : f (pLog x) = pLog (f x) :=
  (map_hasSum_pLogTerm f hf hu h.hasSum).tsum_eq.symm

@[simp]
lemma pLog_one : pLog (1 : A) = 0 := by
  simp [pLog, pLogTerm]

end OAI.RingTheory.Langlands
