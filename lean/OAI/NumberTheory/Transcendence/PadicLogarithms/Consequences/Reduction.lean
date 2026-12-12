module
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Main
public import OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Reduction of independence to the local setting

Given linearly independent logarithms, change scale by positive
integers so the local quantitative estimate applies (also the
starting point for our measure bound). In particular this gives
nonvanishing; return to the original scale. This proves the first
assertion of `thm:main`.
-/

noncomputable section
namespace PadicComplex

public lemma log_prod {ι : Type*} {p : ℕ} [Fact p.Prime]
    {s : Finset ι} {x : ι → ℂ_[p]} (hne : ∀ i ∈ s, x i ≠ 0) :
    log (∏ i ∈ s, x i) = ∑ i ∈ s, log (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_one]
  | @insert i s hi IH =>
    rw [Finset.forall_mem_insert] at hne
    rw [Finset.prod_insert hi, Finset.sum_insert hi, log_mul hne.1
      (Finset.prod_ne_zero_iff.mpr hne.2), IH hne.2]

end PadicComplex

namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial

section
variable {p : ℕ} [hp : Fact p.Prime]

/-- The local quantitative estimate applies after rescaling, for any finite
linearly independent list of algebraic logarithms. -/
public theorem rescale_bound (h : LocalLaw) {s : ℕ} (hs : 0 < s)
    (a : Fin s → ℂ_[p]) (hne : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hli : LinearIndependent ℚ (log ∘ a)) :
    ∃ m : Fin s → ℕ, (∀ i, 0 < m i) ∧
      ∀ d : ℕ, ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → ∀ A : MvPolynomial (Fin s) ℤ,
        A ≠ 0 → A.totalDegree ≤ d → (∀ k, ‖A.coeff k‖ ≤ H) →
        H ^ (-C) ≤ ‖aeval (fun i => (m i : ℂ_[p]) * log (a i)) A‖ := by
  have hp' := hp.out.pos
  have hr : 0 < ((p : ℝ)^4)⁻¹ := by positivity
  choose m hm z hz using fun i => exists_power_close (hne i) hr
  let b (i : Fin s) := a i ^ m i * (p : ℂ_[p]) ^ z i
  have bne (i) : b i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hne i)) (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp'.ne'))
  have bl (i) : log (b i) = m i * log (a i) :=
    (isLog p).balanced (hne i) (m i) (z i)
  have balg (i) : IsAlgebraic ℚ (b i) :=
    mem_algebraicClosure_iff.mp (mul_mem
      (pow_mem (mem_algebraicClosure_iff.mpr (halg i)) _) (zpow_mem (natCast_mem _ _) _))
  have bindep (n : Fin s → ℤ) (hn : ∏ i, b i ^ n i = 1) : n = 0 := by
    have hen := congrArg log hn
    rw [log_prod (fun i _ => zpow_ne_zero (n i) (bne i)), log_one] at hen
    funext i
    have hi := Fintype.linearIndependent_iff.mp hli (fun i => (n i : ℚ) * m i)
    have hne' : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    refine Int.cast_eq_zero.mp ((mul_eq_zero.mp (hi ?_ i)).resolve_right hne')
    simpa [log_zpow, bl, Algebra.smul_def, mul_assoc] using hen
  refine ⟨m, hm, fun d => ?_⟩
  obtain ⟨C, Cpos, hC⟩ := h p s hs b balg hz bindep (max 2 d) (le_max_left ..)
  rw [← show log ∘ b = _ from funext bl]
  exact ⟨C, Cpos, fun H hH A hA hd => hC H hH A hA (hd.trans (le_max_right ..))⟩

end

/-- Untwisting a diagonal change of scale. -/
private lemma unscale {ι K E : Type*} [Field K] [Field E] [Algebra K E]
    (m : ι → K) (hm : ∀ i, m i ≠ 0) (x : ι → E)
    (h : AlgebraicIndependent K (fun i => m i • x i)) :
    AlgebraicIndependent K x := by
  let f := aeval (R := K) (fun i => C (m i) * X i)
  let g := aeval (R := K) (fun i => C (m i)⁻¹ * X i)
  have hfg : f.comp g = AlgHom.id _ _ := by
    ext1 i
    simp only [f, g, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq,
      AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm i), map_one, one_mul]
  have he : (aeval (fun i => m i • x i)).comp g = aeval x := by
    ext i
    simp only [g, AlgHom.comp_apply, aeval_X, map_mul, aeval_C]
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm i), map_one, one_mul]
  have hg : Function.Injective g :=
    (show Function.LeftInverse f g from DFunLike.congr_fun hfg).injective
  unfold AlgebraicIndependent at *
  rw [← he]
  exact h.comp hg

private lemma bound_coeff {ι : Type*} (A : MvPolynomial ι ℤ) :
    ∃ H : ℝ, 2 ≤ H ∧ ∀ k, ‖A.coeff k‖ ≤ H := by
  refine ⟨max 2 (∑ k ∈ A.support, ‖A.coeff k‖), le_max_left .., fun k => ?_⟩
  by_cases hk : A.coeff k = 0
  · rw [hk, norm_zero]
    exact le_max_of_le_left (by norm_num)
  exact le_max_of_le_right (Finset.single_le_sum (fun _ _ => norm_nonneg _) (mem_support_iff.mpr hk))

section
variable {p : ℕ} [hp : Fact p.Prime]

-- Prioritize the rational scalar multiplication from the algebra structure
-- (vs an alternative definition via completion).
local instance (priority := 2000) : SMul ℚ ℂ_[p] := Algebra.toSMul

private lemma independence_fin (h : LocalLaw) {s : ℕ} (hs : 0 < s)
    (a : Fin s → ℂ_[p]) (hne : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hli : LinearIndependent ℚ (log ∘ a)) :
    AlgebraicIndependent (cpAlg p) (log ∘ a) := by
  obtain ⟨m, hm, hbound⟩ := rescale_bound h hs a hne halg hli
  have hi : AlgebraicIndependent ℤ (fun i => (m i : ℂ_[p]) * log (a i)) := by
    rw [algebraicIndependent_iff]
    intro A hroot
    by_contra hA
    obtain ⟨C, _, hl⟩ := hbound A.totalDegree
    obtain ⟨H, hH, hcoeff⟩ := bound_coeff A
    have hb := hl H hH A hA le_rfl hcoeff
    rw [hroot, norm_zero] at hb
    exact (Real.rpow_pos_of_pos (by linarith : 0 < H) (-C)).not_ge hb
  have : Algebra.IsAlgebraic ℤ ℚ :=
    IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  apply AlgebraicIndependent.algebraicClosure
  apply unscale (fun i => (m i : ℚ)) (fun i => Nat.cast_ne_zero.mpr (hm i).ne')
  simpa only [Function.comp_apply, Algebra.smul_def, map_natCast] using hi.extendScalars ℚ
end

public theorem Independence.assemblyStep : LocalLaw → Independence := by
  intro h p hp ι a hne halg hli
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  rcases isEmpty_or_nonempty t with hempty | hnon
  · exact algebraicIndependent_empty_type
  let e := Fintype.equivFin t
  have hi := independence_fin h Fintype.card_pos (fun i => a (e.symm i))
    (fun _ => hne _) (fun _ => halg _)
    (hli.comp _ (Subtype.val_injective.comp e.symm.injective))
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using hi.comp _ e.injective

end OAI.NumberTheory.Transcendence.PadicLogarithms
