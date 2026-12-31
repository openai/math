module

public import OAI.NumberTheory.Langlands.PNT.EulerEst.VP.Vallee
public import OAI.NumberTheory.Langlands.HeckeChar.Euler
public import OAI.NumberTheory.Langlands.HeckePNT
import OAI.NumberTheory.Langlands.PNT.ExpPositive.Landau
import OAI.NumberTheory.Langlands.LocalEulerFactors
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
Local positivity and the Landau argument for the quadratic case.
-/

public section
namespace OAI.NumberTheory.Langlands.PNT.HeckeVP

open Langlands
open EulerEst

variable {K : Type} [Field K] [NumberField K] {χ : HeckeChar K}
local notation "Z" => (1 : HeckeChar K)

lemma one_atPrime (v : FinPlace K) : (Z).atPrime v = 1 := by
  simp [HeckeChar.atPrime, LocalChar.roots]

private lemma local_eq (v : FinPlace K) (s : ℂ) :
    χ.euler.localFinite v s = (1 - χ.atPrime v * (v.q : ℂ)^(-s))⁻¹ := by
  rw [EulerData.localFinite_apply, HeckeChar.euler_roots, HeckeChar.atPrime, LocalChar.roots]
  split <;> simp

private lemma coeff_eq (p : FinPlace K × ℕ+) :
    χ.euler.coeff p = χ.atPrime p.1 ^ (p.2 : ℕ) := by
  rw [EulerData.coeff, HeckeChar.euler_roots, HeckeChar.atPrime, LocalChar.roots]
  split <;> simp [p.2.pos.ne']

private lemma square (v : FinPlace K) :
    χ.atPrime v = 0 ∨ (χ^2).atPrime v = χ.atPrime v ^ 2 := by
  by_cases h : (χ.localComponent v.toPlace).Unramified
  · right
    simp [sq, HeckeChar.atPrime, h.roots_eq, (h.mul h).roots_eq]
  · left
    simp [HeckeChar.atPrime, LocalChar.roots_eq_zero h]

private lemma pos_poly (z : ℂ) (hz : ‖z‖ ≤ 1) :
    0 ≤ (3 + 4*z + z^2).re := by
  have : z.re*z.re + z.im*z.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hz
  simp [sq]; nlinarith [sq_nonneg (z.re + 1)]

lemma positive (hu : χ.IsUnitary) : VP.Positive (Z).euler χ.euler (χ^2).euler := by
  intro p w hw
  rw [coeff_eq, coeff_eq, coeff_eq, one_atPrime, one_pow, mul_one]
  have hw' {η : HeckeChar K} (h : η.IsUnitary) : ‖η.atPrime p.1 ^ (p.2 : ℕ)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (HeckeChar.atPrime_norm_le h _)
  rcases square (χ := χ) p.1 with h|h
  · rw [h, zero_pow p.2.pos.ne', mul_zero, zero_mul, add_zero]
    set x := (χ ^ 2).atPrime p.1 ^ (p.2 : ℕ) * w ^ 2
    have hx : ‖x‖ ≤ 1 := by
      rw [show x = _ from rfl, norm_mul, norm_pow w, hw, one_pow, mul_one]
      apply hw'
      intro x; simp [sq, hu x]
    simp
    linarith [neg_le_of_abs_le (Complex.abs_re_le_norm x)]
  · rw [h, pow_right_comm, ← mul_pow, mul_assoc]
    apply pos_poly
    rw [norm_mul, hw, mul_one]; exact hw' hu

private lemma zero_arch : (Z).euler.archFactor.ord 0 < 0 := by
  classical
  have h0 : (0 : ℂ) ∈ (Z).euler.shifts := by
    let v : NumberField.InfinitePlace K := Classical.arbitrary _
    have : 0 ∈ (Z).euler.arch v := by
      rw [HeckeChar.euler_arch, HeckeChar.localComponent_one, LocalChar.shifts]
      split <;> simp [LocalChar.shift]
    exact Multiset.mem_of_le (Finset.single_le_sum (f := (Z).euler.arch)
      (fun _ _ => Multiset.zero_le _) (Finset.mem_univ v)) this
  rw [EulerData.archFactor, MerUnits.ord_ofShifts, neg_lt_zero, Int.natCast_pos]
  exact Multiset.countP_pos.mpr ⟨0,h0,0,by simp⟩

private lemma pos_local (hχ : χ^2 = 1) (v : FinPlace K) :
    ExpPositive (fun x => (Z).euler.localFinite v (2-x) * χ.euler.localFinite v (2-x)) := by
  simp only [local_eq, one_atPrime, one_mul]
  apply ExpPositive.factor_quad v.one_lt_q
  rcases square (χ := χ) v with h|h
  · exact Or.inl h
  · rw [hχ, one_atPrime] at h
    exact Or.inr (sq_eq_one_iff.mp h.symm)

open scoped ComplexOrder in
lemma quadratic (hZ : Pair (Z).euler 1 1 0) {b : ℕ} (h : Pair χ.euler b 1 0)
    (hsq : χ^2 = 1) : χ.euler.completed.ord 1 ≤ 0 := by
  by_contra! hz
  have hz0 : 0 < χ.euler.completed.ord 0 := by
    obtain ⟨_,he⟩ := h.fe
    rw [he.ord]; simpa
  have hc (z) : 0 ≤ (Z).euler.completed.ord z + χ.euler.completed.ord z := by
    by_cases zp : z = 1 ∨ z = 0
    · rcases zp with rfl|rfl
      · have := hZ.at_p; omega
      · have := hZ.at_q; omega
    · exact add_nonneg (le_of_not_gt (fun g => zp (hZ.poles z g)))
        (le_of_not_gt (fun g => zp (h.poles z g)))
  let P := (Z).euler.L * χ.euler.L
  have hl (z) : -(Z).euler.archFactor.ord z ≤ P.ord z := by
    have g := hc z
    rw [EulerData.ord_completed] at g
    rw [MerUnits.ord_mul]
    linarith [χ.euler.ord_completed_le z]
  let F (z) := P (2-z)
  have fd : Differentiable ℂ F :=
    (show Differentiable ℂ P from fun z => ((P.ord_nonneg_iff z).mp
      (le_trans (neg_nonneg.mpr ((Z).euler.ord_archFactor_nonpos _)) (hl z))).differentiableAt).comp
        ((differentiable_const (2:ℂ)).sub differentiable_id)
  have ne : F 0 ≠ 0 := by
    have hs : 0 + 1 < ((2:ℂ)-0).re := by norm_num
    apply (P.ord_eq_zero_iff _).mp
    rw [MerUnits.ord_mul, hZ.continuation.ord_L hZ.tempered.growth hs,
      h.continuation.ord_L h.tempered.growth hs, add_zero]
  have pos : ExpPositive (fun x => F x) := by
    refine ExpPositive.hasProd (pos_local hsq) (fun x hx => ?_)
    have hx' : 0+1 < ((2:ℂ)-x).re := by simp; linarith
    dsimp only [F,P]
    rw [MerUnits.mul_apply_left (hZ.continuation.L_ne_zero hZ.tempered.growth hx')]
    exact (hZ.continuation.hasProd hZ.tempered.growth hx').mul
      (h.continuation.hasProd h.tempered.growth hx')
  have non := (P.ord_eq_zero_iff _).mpr (pos.landau_ne fd ne (by norm_num : (0:ℂ) ≤ 2))
  rw [sub_self] at non
  exact ((neg_pos.mpr zero_arch).trans_le (hl 0)).ne' non

end OAI.NumberTheory.Langlands.PNT.HeckeVP
