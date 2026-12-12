module

public import OAI.NumberTheory.Transcendence.Modularity.Volume.Height
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Valuation.Integral

/-!
# Determinant bounds

* Ultrametric: a square determinant of integral entries is bounded in
  absolute value by a subdeterminant on any prescribed subset of rows.
* Archimedean to non-archimedean: a lower bound for a Galois-stable-row
  nonsingular determinant of algebraic integers, from an archimedean
  upper bound.
-/

namespace OAI.NumberTheory.Transcendence.Modularity.Volume

section minors

open Matrix

variable {K I : Type*} [NormedField K] [IsUltrametricDist K] [Fintype I] [DecidableEq I]

open Function

private theorem minorFin {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (r : I → Fin n) (hr : Injective r) : ∃ c, ‖A.det‖ ≤ ‖(A.submatrix r c).det‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases onto : Surjective r
    · let e := Equiv.ofBijective r ⟨hr, onto⟩
      exact ⟨r, le_of_eq (congrArg _ (det_submatrix_equiv_self e A).symm)⟩
    unfold Surjective at onto
    push Not at onto
    obtain ⟨i, hi⟩ := onto
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      obtain ⟨j, -, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ
        (fun j => (-1) ^ (i.val + j.val) * A i j * (A.submatrix i.succAbove j.succAbove).det)
      rw [← det_succ_row, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
      choose s hs using fun a => Fin.exists_succAbove_eq (hi a)
      have e : i.succAbove ∘ s = r := funext hs
      obtain ⟨c, hc⟩ := ih n (by omega) (A.submatrix i.succAbove j.succAbove)
        (fun _ _ => hA _ _) s (Injective.of_comp (show Injective (i.succAbove ∘ s) from e.symm ▸ hr))
      rw [submatrix_submatrix, e] at hc
      exact ⟨_, h.trans ((mul_le_of_le_one_left (norm_nonneg _) (hA i j)).trans hc)⟩

public theorem minor_le {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J K)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (r : I → J) (hr : Injective r) :
    ∃ c, ‖A.det‖ ≤ ‖(A.submatrix r c).det‖ := by
  let e := Fintype.equivFin J
  obtain ⟨c, hc⟩ := minorFin (A.submatrix e.symm e.symm) (fun _ _ => hA _ _)
    (e ∘ r) (e.injective.comp hr)
  rw [det_submatrix_equiv_self, submatrix_submatrix, ← comp_assoc, Equiv.symm_comp_self,
    id_comp] at hc
  exact ⟨_, hc⟩

end minors

variable (p : Nat.Primes)

public theorem norm_le_one_of_integral {x : ℂ} (h : IsIntegral ℤ x) :
    ‖(ιp p).symm x‖ ≤ 1 := by
  let v := NormedField.valuation (K := PadicAlgCl p)
  have h' := h.map (ιp p).symm.toRingHom.toIntAlgHom
  exact (Valuation.integer.integers v).mem_of_integral h'.tower_top

public theorem lower {x : ℂ} (hx : x ≠ 0) (h : IsIntegral ℤ x)
    (fixed : ∀ σ : Gal(ℂ/ℚ), σ x = x) :
    1 ≤ ‖(ιp p).symm x‖ * ‖x‖ := by
  obtain ⟨q, rfl⟩ := (Fields.fixed_iff ℚ x).mp fixed
  have hq : IsIntegral ℤ q := h.tower_bot (algebraMap ℚ ℂ).injective
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  rw [eq_intCast, map_intCast] at hx ⊢
  have hn := Int.cast_ne_zero.mp hx
  -- As in Deep.N.cast_bound for natCast.
  have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
  rw [map_intCast, mul_comm, Complex.norm_intCast,
    ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hn),
    Padic.valuation_intCast, zpow_neg, zpow_natCast,
    ← div_eq_mul_inv, one_le_div (pow_pos hp _)]
  rw [← Int.cast_abs, ← Nat.cast_natAbs, padicValInt]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (pow_padicValNat_dvd (p := p.val))

public theorem det_lower {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (hne : A.det ≠ 0) (hi : ∀ i j, IsIntegral ℤ (A i j))
    (stable : ∀ σ : Gal(ℂ/ℚ), ∃ e : Equiv.Perm I, ∀ i j, σ (A i j) = A (e i) j) :
    1 ≤ ‖(A.map (ιp p).symm).det‖ * ‖A.det‖ := by
  rw [show (A.map (ιp p).symm).det = (ιp p).symm A.det from ((ιp p).symm.map_det A).symm,
    ← one_le_pow_iff_of_nonneg (by positivity) (by decide : (2 : ℕ) ≠ 0), mul_pow,
    ← norm_pow, ← norm_pow, ← map_pow]
  apply lower p (pow_ne_zero 2 hne) ((IsIntegral.det hi).pow 2)
  intro σ
  obtain ⟨e, he⟩ := stable σ
  have : σ.mapMatrix A = A.submatrix e id := Matrix.ext he
  rw [map_pow, σ.map_det, this, Matrix.det_permute, mul_pow, ← Int.cast_pow,
    ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one, one_mul]

end OAI.NumberTheory.Transcendence.Modularity.Volume
