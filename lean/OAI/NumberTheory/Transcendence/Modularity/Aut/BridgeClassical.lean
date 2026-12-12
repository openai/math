module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Hecke
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Pairing
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.BoundedDen
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Extraction and height of newforms

Classical consequences used in modularity.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane Filter
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight

/-- Given a cusp form with prescribed Hecke recurrence at almost all primes,
there is a newform realizing the same (trace, determinant) pair there. -/
def Extraction : Prop :=
  ∀ (m N : ℕ) [NeZero N] (f : Forms m N), f ≠ 0 → ∀ (A D : ℕ → ℂ),
    GoodEigen A D (coeff f) →
    ∃ g : Newform m, g.level ∣ N ∧
      ∀ᶠ p : ℕ in atTop, p.Prime → g.a p = A p ∧ neb m g.eps p = D p

/-- Integrality of all coefficients. -/
class Integrality : Prop where
  a_int {m : ℕ} (f : Newform m) (n : ℕ) : IsIntegral ℤ (f.a n)

variable {m N : ℕ}

theorem eps_integral [NeZero N] (ε : DirichletCharacter ℂ N) (d : ZMod N) :
    IsIntegral ℤ (ε d) := by
  by_cases hd : IsUnit d
  · obtain ⟨u,rfl⟩ := hd
    refine IsIntegral.of_pow (n := Nat.card (ZMod N)ˣ) Nat.card_pos ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
    exact isIntegral_one
  · rw [MulChar.map_nonunit _ hd]; exact isIntegral_zero

open IntermediateField NumberField

theorem integral_of_bounded_powers {z : ℂ} (hz : IsIntegral ℚ z) {D : ℕ} (hD : 0 < D)
    (h : ∀ n : ℕ, IsIntegral ℤ ((D : ℂ) * z^n)) : IsIntegral ℤ z := by
  let K := ℚ⟮z⟯
  have : Module.Finite ℚ K := adjoin.finiteDimensional hz
  have : NumberField K := of_module_finite ℚ K
  let x : K := ⟨z, mem_adjoin_simple_self ℚ z⟩
  let j := K.val.restrictScalars ℤ
  change IsIntegral ℤ (j x)
  apply (isIntegral_algHom_iff j K.val.injective).mpr
  apply isIntegral_trans (A := 𝓞 K) x
  apply IsAlmostIntegral.isIntegral
  refine ⟨D, by simp [hD.ne'], fun n => ?_⟩
  rw [Algebra.smul_def, map_natCast]
  have a : IsIntegral ℤ ((D:K) * x^n) := by
    apply (isIntegral_algHom_iff j K.val.injective).mp
    rw [map_mul, map_natCast, map_pow]
    exact h n
  exact ⟨⟨_,a⟩,rfl⟩

theorem Integrality.assemblyStep [Theory] [Elliptic.BoundedDen] : Integrality where
  a_int f t := by
    obtain rfl|ht := Nat.eq_zero_or_pos t
    · rw [f.a_zero]; exact isIntegral_zero
    obtain ⟨D,hD,h⟩ := Elliptic.BoundedDen.bounded
      (ModularFormClass.modularForm f.form) (Theory.algebraic f)
    change ∀ n, IsIntegral ℤ ((D:ℂ) * f.a n) at h
    have aux (k n : ℕ) : IsIntegral ℤ ((D:ℂ) * f.a t ^ k * f.a n) := by
      induction k generalizing n with
      | zero => simpa using h n
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, mul_assoc,
          f.hecke.eq_heckeCoeff f.a_zero ht n, heckeCoeff, Finset.mul_sum]
        apply IsIntegral.sum
        intro d _
        rw [mul_left_comm]
        refine IsIntegral.mul ?_ (ih _)
        exact IsIntegral.mul ((isIntegral_natCast _).pow _) (eps_integral _ _)
    exact integral_of_bounded_powers (Theory.algebraic f t) hD fun k =>
      by simpa [f.a_one] using aux k 1

/-! ### Archimedean bound -/

namespace Newform

private theorem sqrt_petersson (k : ℤ) (h : ℍ → ℂ) (z : ℍ) :
    Real.sqrt ‖petersson k h h z‖ = ‖h z‖ * Real.sqrt (z.im ^ k) := by
  simp only [petersson, norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos z.im_pos, Complex.norm_conj, ← pow_two]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Sup-norm operator bound applied to a newform. -/
theorem op_bound (f : Newform m) (n : ℕ) (hn : 0 < n) :
    ‖f.a n‖ ≤ Fintype.card (Index n) * Real.sqrt ((n:ℝ)^m) := by
  let w (z : ℍ) := Real.sqrt (z.im ^ wt m)
  let p z := Real.sqrt ‖petersson (wt m) f f z‖
  have b : BddAbove (Set.range p) := by
    obtain ⟨C,h⟩ := petersson_b f.global f.global
    exact ⟨Real.sqrt C, Set.forall_mem_range.mpr fun z => Real.sqrt_le_sqrt (h z)⟩
  have pos : 0 < ⨆ z, p z := by
    obtain ⟨z,hz⟩ := Function.ne_iff.mp f.ne_zero
    apply lt_of_lt_of_le _ (le_ciSup b z)
    unfold p; rw [sqrt_petersson]
    exact mul_pos (norm_pos_iff.mpr hz) (Real.sqrt_pos.mpr (zpow_pos z.im_pos _))
  apply le_of_mul_le_mul_right _ pos
  rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
  refine ciSup_le fun z => ?_
  rw [show p z = ‖f z‖ * w z from sqrt_petersson .., ← mul_assoc, ← norm_smul]
  change ‖(f.a n • (f : ℍ → ℂ)) z‖ * _ ≤ _
  rw [← f.op_eq hn, op_eq_sum, Finset.sum_apply]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (Real.sqrt_nonneg _)).trans ?_
  rw [Finset.sum_mul, mul_assoc]
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  apply Finset.sum_le_card_nsmul
  intro i _
  rw [Pi.smul_apply, norm_smul]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
    (DirichletCharacter.norm_le_one ..)) (Real.sqrt_nonneg _)).trans ?_
  have det : i.mat.det.val = n := by rw [Index.mat, det_B i.pos_q, ← Nat.cast_mul, i.mul]
  rw [← sqrt_petersson, slash_rat, petersson_slash, abs_of_pos (toReal_pos i.det_pos),
    sigma_apply i.det_pos, toReal_det, det, show wt m - 2 = (m:ℤ) from add_sub_cancel_right ..,
    norm_mul, Real.sqrt_mul (norm_nonneg _), norm_zpow, zpow_natCast]
  push_cast
  rw [Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (le_ciSup b _) (Real.sqrt_nonneg _)

theorem norm_a_le (f : Newform m) (n : ℕ) : ‖f.a n‖ ≤ (n:ℝ)^(m+2) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [a_zero]
  have le : Fintype.card (Index n) ≤ n^2 := by
    have ha (i : Index n) : i.a-1 < n :=
      lt_of_lt_of_le (Nat.sub_lt i.a_pos one_pos) (Nat.le_of_dvd hn i.dvd)
    have hb (i : Index n) : i.b < n := i.lt.trans_le (Nat.div_le_self ..)
    let e (i : Index n) : Fin n × Fin n := (⟨_,ha i⟩, ⟨_,hb i⟩)
    have inj : Function.Injective e := by
      intro i j h
      have : i.a-1 = j.a-1 := congrArg (fun p => p.1.val) h
      exact Index.ext (by have := i.a_pos; have := j.a_pos; omega)
        (congrArg (fun p => p.2.val) h)
    simpa [pow_two] using Fintype.card_le_of_injective e inj
  refine (f.op_bound n hn).trans ?_
  rw [pow_add, mul_comm ((n:ℝ)^m)]
  exact mul_le_mul (by exact_mod_cast le)
    (Real.sqrt_le_left (by positivity) |>.mpr (le_self_pow₀
      (one_le_pow₀ (by exact_mod_cast hn)) (by decide)))
    (Real.sqrt_nonneg _) (by positivity)

end Newform
end OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
