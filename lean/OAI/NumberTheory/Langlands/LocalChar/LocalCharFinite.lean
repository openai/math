module

public import OAI.NumberTheory.Langlands.LocalCharMap
public import OAI.NumberTheory.Langlands.LocalChar.Finite
public import OAI.NumberTheory.Langlands.LocalWeil.Degree
public import OAI.NumberTheory.Langlands.Param.EulerRoots

/-!
# Finite place parameters of lines
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Param LocalReciprocity LocalWeil WeilDegree

variable [LocalReciprocity] {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] (χ : LocalChar K)

theorem toParam_normPow (s : ℂ) :
    (normPow K s).toParam = (1 : Param (LocalWeil K)).twist s := by
  ext w
  rw [char_toParam, coe_normPow, modulus_classGeom, Real.log_exp, ntime_apply_na,
    char_twist, time_eq, char_one, Pi.one_apply, mul_one]
  rfl

theorem twist_toParam (s : ℂ) :
    χ.toParam.twist s = (χ * normPow K s).toParam := by
  rw [toParam_mul, toParam_normPow, mul_twist, mul_one]

theorem toParam_unram (z : ℂˣ) :
    (unram K z).toParam = unramLine (LocalWeil K) z := by
  ext w
  have : ordInt (classGeom K w : K) = -deg w := by
    change (ordHom K (classGeom K w)).toAdd = _
    rw [classGeom_apply, map_inv, ordHom_classArith]
    rfl
  rw [char_toParam, char_unramLine _ z.ne_zero, unram_apply, this, Units.val_zpow_eq_zpow_val]

theorem Unramified.toParam_eq {χ : LocalChar K} (h : χ.Unramified) :
    χ.toParam = unramLine (LocalWeil K) (χ (uniformizer K)) :=
  (congr_arg LocalChar.toParam h.eq_unram).trans (toParam_unram _)

theorem trivialOn_toParam_inertia :
    χ.toParam.TrivialOn (inertia (LocalWeil K)) ↔ χ.Unramified := by
  constructor
  · intro h
    have hs : χ.toParam.Simple := simple_lineUnit _
    obtain ⟨z,hz,e⟩ := hs.exists_unramLine h
    have he : χ = unram K (Units.mk0 z hz) :=
      toParam_injective (e.trans (toParam_unram (K := K) (Units.mk0 z hz)).symm)
    rw [he]
    simp
  · intro h
    rw [h.toParam_eq]
    exact trivialOn_unramLine ..

theorem unramified_sp_zero_toParam :
    (χ.toParam.sp 0).Unramified ↔ χ.Unramified := by
  rw [unramified_sp_zero, trivialOn_toParam_inertia]

theorem eulerRoots_sp_zero_toParam : (χ.toParam.sp 0).eulerRoots = χ.roots := by
  by_cases h : χ.Unramified
  · rw [h.roots_eq, ((unramified_sp_zero_toParam χ).mpr h).eulerRoots_frob, sp_zero,
      roots_comp, h.toParam_eq]
    exact roots_unramLine _ (χ (uniformizer K)).ne_zero
  · rw [roots_eq_zero h, ← Multiset.card_eq_zero]
    have : (χ.toParam.sp 0).eulerRoots.card < (χ.toParam.sp 0).dim := by
      rw [lt_iff_le_and_ne, Ne, card_eulerRoots_eq, unramified_sp_zero_toParam]
      exact ⟨card_eulerRoots_le _, h⟩
    rw [dim_sp, dim_toParam] at this
    omega

end OAI.NumberTheory.Langlands.LocalChar
