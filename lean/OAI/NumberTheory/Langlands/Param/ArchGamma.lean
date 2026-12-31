module

public import OAI.NumberTheory.Langlands.Param.ArchGammaDefs
public import OAI.NumberTheory.Langlands.ArchGamma.GammaIdentities
public import OAI.NumberTheory.Langlands.LocalWeil.ArchTime
public import OAI.NumberTheory.Langlands.ParamTwist
import OAI.NumberTheory.Langlands.ArchFactors

/-!
# Archimedean gamma factor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open ArchBlock ArchGamma MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] (P Q : Param (LocalWeil K))

@[simp] theorem archL_zero : (0 : Param (LocalWeil K)).archL = 1 := by simp [archL]

@[simp] theorem archL_add : (P + Q).archL = P.archL * Q.archL := by simp [archL]

@[simp] theorem archL_multiset_sum (s : Multiset (Param (LocalWeil K))) :
    s.sum.archL = (s.map (·.archL)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [ih]

@[simp] theorem archL_sum {ι : Type*} (s : Finset ι) (p : ι → Param (LocalWeil K)) :
    (∑ i ∈ s, p i).archL = ∏ i ∈ s, (p i).archL := by
  change (s.val.map p).sum.archL = (s.val.map (fun i => (p i).archL)).prod
  rw [archL_multiset_sum, Multiset.map_map]
  rfl

@[simp] theorem archL_nsmul (n : ℕ) (x : Param (LocalWeil K)) :
    (n • x).archL = x.archL ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, archL_add, ih, pow_succ]

@[simp] theorem archGamma_zero : (0 : Param (LocalWeil K)).archGamma = 1 := by simp [archGamma]

@[simp] theorem archGamma_add : (P + Q).archGamma = P.archGamma * Q.archGamma := by
  simp [archGamma]
  rw [mul_mul_mul_comm, mul_div_mul_comm]

@[simp] theorem archGamma_multiset_sum (s : Multiset (Param (LocalWeil K))) :
    s.sum.archGamma = (s.map (·.archGamma)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [ih]

@[simp] theorem archGamma_sum {ι : Type*} (s : Finset ι) (p : ι → Param (LocalWeil K)) :
    (∑ i ∈ s, p i).archGamma = ∏ i ∈ s, (p i).archGamma := by
  change (s.val.map p).sum.archGamma = (s.val.map (fun i => (p i).archGamma)).prod
  rw [archGamma_multiset_sum, Multiset.map_map]
  rfl

@[simp] theorem archGamma_nsmul (n : ℕ) (x : Param (LocalWeil K)) :
    (n • x).archGamma = x.archGamma ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, archGamma_add, ih, pow_succ]

@[simp] theorem archL_twist (s : ℂ) : (P.twist s).archL = P.archL.translate s := by
  rw [archL, archL, translate_ofShifts, shifts_twist]
  simp [add_comm]

@[simp] theorem archGamma_twist (s : ℂ) :
    (P.twist s).archGamma = P.archGamma.translate s := by
  simp [archGamma, sub_eq_add_neg]

theorem archL_param {b : ArchBlock} (hd : b.degree = absDegree K) :
    (b.param K).archL = ofShifts b.shifts := by rw [archL, shifts_param hd]

theorem archGamma_real (hr : absDegree K = 1) (e : Fin 2) (t : ℂ) :
    ((real e t).param K).archGamma = GLine e t := by
  have hd : (real e t).degree = absDegree K := hr.symm
  rw [archGamma, archEps_param hd, archL_param hd, dual_param, archL_param (by simpa)]
  simp [ArchBlock.dual, ArchBlock.shifts, eps, iPow, GLine, i, R]

theorem archGamma_plane (hr : absDegree K = 1) (k : ℕ+) (t : ℂ) :
    ((plane k t).param K).archGamma = GP k.val t := by
  have hd : (plane k t).degree = absDegree K := hr.symm
  rw [archGamma, archEps_param hd, archL_param hd, dual_param, archL_param (by simpa),
    ArchBlock.dual, ArchBlock.shifts, ArchBlock.shifts, ofShifts_Gammaℂ, ofShifts_Gammaℂ]
  simp [eps, iPow, GP, i, zpow_add, pow_succ, C]

theorem archGamma_complex (hc : absDegree K = 2) (m : ℤ) (t : ℂ) :
    ((complex m t).param K).archGamma = GP m t / i := by
  have hd : (complex m t).degree = absDegree K := hc.symm
  have h : GP m t = GP m.natAbs t := by
    rcases le_total 0 m with hm | hm
    · simp [abs_of_nonneg hm]
    · simp [abs_of_nonpos hm]
  rw [archGamma, archEps_param hd, archL_param hd, dual_param, archL_param (by simpa),
    ArchBlock.dual, ArchBlock.shifts, ArchBlock.shifts, Int.natAbs_neg,
    ofShifts_Gammaℂ, ofShifts_Gammaℂ, h, GP, zpow_add, zpow_one,
    mul_comm _ i, mul_assoc, mul_div_assoc i _ (C _), mul_div_cancel_left]
  rw [zpow_natCast, Int.cast_natCast, eps, map_pow]
  rfl

end OAI.NumberTheory.Langlands.Param
