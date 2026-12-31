module

public import OAI.NumberTheory.Langlands.Param.ArchDetector
public import OAI.NumberTheory.Langlands.LocalChar
import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.Param.GammaLines

/-!
# Unitary uniqueness from character-twist divisors

Translate to allow arbitrary character twists. Gamma expansion by lines then allows arbitrary
parameter twists, and we conclude by the tensor detector.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open Langlands

open Langlands.MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {P Q : Param (LocalWeil K)}

theorem ord_archGamma_mul_eq
    (h : ∀ χ : LocalChar K, χ.IsUnitary → ∀ s,
      (P * χ.toParam).archGamma.ord s = (Q * χ.toParam).archGamma.ord s)
    (A : Param (LocalWeil K)) (s : ℂ) :
    (A * P).archGamma.ord s = (A * Q).archGamma.ord s := by
  have hχ (χ : LocalChar K) :
      (χ.toParam * P).archGamma.ord s = (χ.toParam * Q).archGamma.ord s := by
    have ht : χ.toParam = χ.unitaryPart.toParam.twist χ.exponent := by
      rw [← mul_one χ.unitaryPart.toParam, ← mul_twist, ← LocalChar.toParam_normPow_arch,
        ← LocalChar.toParam_mul, LocalChar.unitaryPart, div_mul_cancel]
    rw [mul_comm _ P, mul_comm _ Q, ht, mul_twist, mul_twist, archGamma_twist,
      archGamma_twist, ord_translate, ord_translate]
    exact h _ χ.unitaryPart_isUnitary _
  rw [archGamma_mul_lines_left, archGamma_mul_lines_left A Q]
  simp [hχ]

theorem Unitary.eq_of_ord_archGamma (hp : P.Unitary) (hq : Q.Unitary)
    (h : ∀ χ : LocalChar K, χ.IsUnitary → ∀ s,
      (P * χ.toParam).archGamma.ord s = (Q * χ.toParam).archGamma.ord s) : P = Q := by
  apply ext_homDim
  intro A ha
  by_cases hu : A.Unitary
  · have e := ord_archGamma_mul_eq h A.dual 0
    rw [hu.ord_archGamma_tensor hp, hu.ord_archGamma_tensor hq] at e
    exact_mod_cast e
  · have hl {B : Param (LocalWeil K)} (hb : B.Unitary) : A.homDim B = 0 := by
      by_contra hn
      exact hu (hb.of_le (ha.le_iff.mpr (Nat.pos_of_ne_zero hn)))
    rw [hl hp, hl hq]

end OAI.NumberTheory.Langlands.Param
