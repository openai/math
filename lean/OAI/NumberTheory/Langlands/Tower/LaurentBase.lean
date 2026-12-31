module

public import OAI.NumberTheory.Langlands.Tower.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Laurent base for a tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

open Polynomial

structure IsLaurent {C : Type} [NormedField C] {S : Set C} {A : Type} [CommRing A]
    (φ : S → A →+* C) : Prop where
  laurent (a : A) : ∃ n : ℕ, ∃ p : C[X], ∀ x : S, φ x a = p.eval (x : C) / (x : C) ^ n
  const (c : C) : ∃ a, ∀ x, φ x a = c
  coord : ∃ a b, a * b = 1 ∧ ∀ x, φ x a = x
  bounded (a : A) : ∃ M, ∀ x, ‖φ x a‖ ≤ M
  cont (a : A) : Continuous (fun x => φ x a)

variable {C : Type} [NormedField C] {S : Set C}

private theorem eval_bound {R} (hr : ∀ x ∈ S, ‖x‖ ≤ R) (p : C[X]) :
    Continuous (fun x : S => p.eval (x : C)) ∧ ∃ M, ∀ x ∈ S, ‖p.eval x‖ ≤ M := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨cp, m, hm⟩ := hp
    obtain ⟨cq, n, hn⟩ := hq
    simp only [eval_add]
    exact ⟨cp.add cq, _, fun x h => (norm_add_le _ _).trans (add_le_add (hm x h) (hn x h))⟩
  | monomial n a =>
    simp only [eval_monomial, norm_mul, norm_pow]
    refine ⟨continuous_const.mul (continuous_subtype_val.pow n), ‖a‖ * R ^ n, fun x h => ?_⟩
    gcongr
    exact hr x h

theorem exists_laurent [CharZero C] {r R : ℝ} (hr : 0 < r)
    (hs : ∀ x ∈ S, r ≤ ‖x‖ ∧ ‖x‖ ≤ R) :
    ∃ A : Type, ∃ _ : CommRing A, CharZero A ∧ IsDomain A ∧ IsIntegrallyClosed A ∧
      ∃ φ : S → A →+* C, IsLaurent φ := by
  let A := Localization.Away (Polynomial.X : C[X])
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (R := C))
  have h0 (x : S) : (x : C) ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (hs _ x.property).1)
  have hu (x : S) : IsUnit (evalRingHom (x : C) Polynomial.X) := by simpa using h0 x
  let φ (x : S) : A →+* C := IsLocalization.Away.lift Polynomial.X (hu x)
  have he (x) (p : C[X]) : φ x (algebraMap _ _ p) = p.eval (x : C) :=
    IsLocalization.Away.lift_eq Polynomial.X (hu x) p
  have la (a) : ∃ (n : ℕ) (p : C[X]), ∀ x, φ x a = p.eval (x : C) / (x : C) ^ n := by
    obtain ⟨n, p, h⟩ := IsLocalization.Away.surj (Polynomial.X : C[X]) a
    refine ⟨n, p, fun x => (eq_div_iff (pow_ne_zero _ (h0 x))).mpr ?_⟩
    simpa only [map_mul, map_pow, he, eval_X] using congrArg (φ x) h
  refine ⟨A, inferInstance, ?_, IsLocalization.isDomain_of_le_nonZeroDivisors A nz,
    isIntegrallyClosed_of_isLocalization A _ nz, φ, la, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun m n h => Nat.cast_injective (R := C[X]) (IsLocalization.injective _ nz
      (by simpa only [map_natCast] using h))⟩
  · exact fun c => ⟨_, fun x => (he x (Polynomial.C c)).trans eval_C⟩
  · obtain ⟨b, hb⟩ := (IsLocalization.Away.algebraMap_isUnit
      (S := A) (Polynomial.X : C[X])).exists_right_inv
    exact ⟨_, b, hb, fun x => (he x Polynomial.X).trans eval_X⟩
  · intro a
    obtain ⟨n, p, hp⟩ := la a
    obtain ⟨M, hM⟩ := (eval_bound (fun x h => (hs x h).2) p).2
    refine ⟨M / r ^ n, fun x => ?_⟩
    rw [hp, norm_div, norm_pow]
    have : 0 ≤ M := (norm_nonneg _).trans (hM _ x.property)
    gcongr
    · exact hM _ x.property
    · exact (hs _ x.property).1
  · intro a
    obtain ⟨n, p, hp⟩ := la a
    rw [funext hp]
    exact (eval_bound (fun x h => (hs x h).2) p).1.div (continuous_subtype_val.pow n)
      (fun x => pow_ne_zero _ (h0 x))

end OAI.NumberTheory.Langlands.Tower
