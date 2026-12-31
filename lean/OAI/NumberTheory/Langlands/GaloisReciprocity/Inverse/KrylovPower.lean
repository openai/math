module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchBound
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchSize.PitchPower
import OAI.LinearAlgebra.Langlands.Companion
import OAI.NumberTheory.Langlands.Linear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Arithmetic pitch recurrence

A Krylov block of formal length n, advanced by a companion matrix
without any simple-root assumption. Integral and archimedean bounds on the
recurrence follow from the scaled characteristic polynomial; the clean
denominator bound in the reverse direction uses that the constant term
is a signed power of the prime.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open LinearAlgebra.Langlands

open Matrix

variable {n : ℕ}

private theorem trace_pow (A : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    (A ^ m).trace = (A.charpoly.roots.map (· ^ m)).sum := by
  rw [trace_eq_sum_roots_charpoly, ← charpoly_toLin', ← charpoly_toLin' A, toLin'_pow]
  rw [LinearMap.roots_charpoly_pow _ (IsAlgClosed.splits _)]

private theorem trace_zpow_eq
    {A B : (Matrix (Fin n) (Fin n) ℂ)ˣ} (h : A.val.charpoly = B.val.charpoly)
    (k : ℤ) :
    (A ^ k).val.trace = (B ^ k).val.trace := by
  cases k with
  | ofNat k => simp [trace_pow, h]
  | negSucc k =>
    have hr (C : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        (C⁻¹).val.charpoly.roots = C.val.charpoly.roots.map (·⁻¹) := by
      rw [← charpoly_toLin', ← charpoly_toLin' C.val]
      apply LinearMap.roots_charpoly_of_mul_eq_one _ (IsAlgClosed.splits _)
      change (toLin' C.val).comp (toLin' (C⁻¹).val) = 1
      rw [← toLin'_mul, Units.mul_inv, toLin'_one]
      rfl
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, trace_pow, trace_pow, hr, hr, h]

variable {E : Type*} [Field E] [CharZero E] {p : Nat.Primes} {d g : ℕ}

private theorem inv_bound {x y : E}
    (hy : y = (p.val : E)^d ∨ y = -(p.val : E)^d)
    (hx : PitchSize p 0 g (y*x)) :
    PitchSize p d g x := by
  have hp : (p.val : E) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rcases hy with rfl | rfl
  · simpa [← mul_assoc, hp] using (PitchSize.prime_pow_inv d).mul hx
  · rw [neg_mul] at hx
    have ht := hx.neg
    rw [neg_neg] at ht
    simpa [← mul_assoc, hp] using (PitchSize.prime_pow_inv d).mul ht

private theorem companion_bounds [NeZero n]
    (c : Fin n → E)
    (hc : ∀ i, PitchSize p 0 g (c i))
    (h0 : c 0 = (p.val : E)^d ∨ c 0 = -(p.val : E)^d) :
    ∃ B : (Matrix (Fin n) (Fin n) E)ˣ, B.val = companion c ∧
      (∀ i j, PitchSize p 0 g (B.val i j)) ∧ (∀ i j, PitchSize p d g (B.inv i j)) := by
  have hp : (p.val : E) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have h : IsUnit (companion c) := by
    rw [isUnit_iff_isUnit_det, companion.det, isUnit_iff_ne_zero]
    rcases h0 with h | h <;> simp [h,hp]
  refine ⟨h.unit, h.unit_spec, ?_, ?_⟩
  · intro i j
    rw [h.unit_spec]
    rcases companion.entries c i j with he | he | he <;> rw [he]
    · exact .zero
    · exact .one
    · exact (hc j).neg
  · intro i j
    rcases companion.inv_entries c h.unit.inv h.unit.val_inv i j with he | he | he | ⟨l, he⟩
    · rw [he]; exact .zero
    · rw [he]; exact .one
    · exact inv_bound h0 (by rw [he]; exact PitchSize.one.neg)
    · exact inv_bound h0 (by rw [he]; exact (hc l).neg)

public theorem krylov_power [NeZero n]
    (hp : 3 ≤ p.val)
    (i : E →+* ℂ)
    (A : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (c : Fin n → E) (he : ∀ j : Fin n, A.val.charpoly.coeff j = i (c j))
    (hc : ∀ j, PitchSize p 0 g (c j))
    (h0 : c 0 = (p.val : E)^d ∨ c 0 = -(p.val : E)^d)
    {C : ℕ} (hCd : d ≤ C) (hCg : n + g ≤ C) :
    ∃ B : (Matrix (Fin n) (Fin n) E)ˣ, ∀ k : ℤ,
      (∀ a, ∑ j : Fin n, i ((B ^ k).val a j) • A.val ^ j.val = (A ^ k).val * A.val ^ a.val) ∧
      i (B ^ k).val.trace = (A ^ k).val.trace ∧
      (∀ a b, PitchBound C p k ((B ^ k).val a b)) ∧ PitchBound C p k (B ^ k).val.trace := by

  obtain ⟨B,hb,h₁,h₂⟩ := companion_bounds c hc h0
  let f : (Matrix (Fin n) (Fin n) E)ˣ →* (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    Units.map i.mapMatrix.toMonoidHom
  have hb' : (f B).val = companion (fun j => i (c j)) := by
    change B.val.map i = _
    rw [hb, companion.map]
  refine ⟨B, fun k => ⟨?_, ?_, PitchSize.matrix_powers hp h₁ h₂ hCd hCg k⟩⟩
  · intro a
    have H := companion.advance _ A (f B) he hb' k a
    rw [← map_zpow] at H
    exact H
  · have H : (f B).val.charpoly = A.val.charpoly := by
      rw [hb']
      exact companion.of_charpoly _ he
    rw [← trace_zpow_eq H, ← map_zpow]
    unfold trace
    rw [map_sum]
    rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
