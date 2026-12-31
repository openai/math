module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.Residue
public import OAI.NumberTheory.Langlands.GlobalDefs
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.Radii

/-!
# Idelic Dirichlet character
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet

open Langlands

open _root_.NumberField
open scoped Classical

variable (v : FinPlace ℚ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

def capChar : cap →ₜ* ℂˣ where
  __ := (χ.toMonoidHom.comp (res N)).toHomUnits
  continuous_toFun := by
    rw [Units.continuous_iff]
    simp only [Units.val_inv_eq_inv_val]
    exact ⟨((res_locallyConstant N).comp χ).continuous,
      ((res_locallyConstant N).comp (fun a => (χ a)⁻¹)).continuous⟩

/-- Idelic Dirichlet character; the inverse accounts for our prime convention. -/
def eta : HeckeChar ℚ := ((capChar χ).comp normal)⁻¹

theorem eta_cap (x : cap) :
    (eta χ (IdeleClass.mk ℚ x) : ℂ) = (χ (res N x))⁻¹ := by
  change (((capChar χ (normal (IdeleClass.mk ℚ x)))⁻¹ : ℂˣ) : ℂ) = _
  rw [normal_mk, Units.val_inv_eq_inv_val]
  rfl

theorem eta_fits (x : Idele ℚ) (a : ℤ)
    (h : ∀ w : FinPlace ℚ, ‖(x w.toPlace : w.Comp)‖ = 1) (hp : 0 < signpost x)
    (ha : ∀ w : FinPlace ℚ, w.p.val ∣ N →
      ‖(a : w.Comp) - x w.toPlace‖ ≤ ‖(N : w.Comp)‖) :
    (eta χ (IdeleClass.mk ℚ x) : ℂ) = (χ a)⁻¹ := by
  let y : cap := ⟨x,(mem_cap _).mpr ⟨h,hp⟩⟩
  have e : Fits N y a := fits_of_bad N ha
  exact (eta_cap χ y).trans (by rw [res_eq N e])

theorem eta_single (u : v.Compˣ) (hu : ‖(u : v.Comp)‖ = 1)
    (a : ℤ) (ha : ‖(a : v.Comp) - u‖ ≤ ‖(N : v.Comp)‖)
    (haw : ∀ w : FinPlace ℚ, w ≠ v → ‖(a : w.Comp) - 1‖ ≤ ‖(N : w.Comp)‖) :
    ((eta χ).localComponent v.toPlace u : ℂ) = (χ a)⁻¹ := by
  rw [HeckeChar.localComponent_apply, ← IdeleClass.mk_single]
  apply eta_fits
  · intro w
    by_cases e : w = v
    · subst w; rwa [Idele.single_same]
    · simp [Idele.single_of_ne (show w.toPlace ≠ v.toPlace by simpa using e)]
  · simp [signpost_eq, Idele.single_of_ne (show arch.toPlace ≠ v.toPlace by simp)]
  · intro w _
    by_cases e : w = v
    · subst w; rwa [Idele.single_same]
    rw [Idele.single_of_ne (show w.toPlace ≠ v.toPlace by simpa using e), Units.val_one]
    exact haw w e

private theorem div_val (w : FinPlace ℚ) (x y : Idele ℚ) :
    ((x/y : Idele ℚ) w.toPlace : w.Comp) =
    (x w.toPlace : w.Comp) / (y w.toPlace : w.Comp) := by
  rw [← Idele.eval_apply, map_div, Units.val_div_eq_div_val]
  rfl

private theorem away_val (w : FinPlace ℚ) (i : Place ℚ) (h : w.toPlace ≠ i)
    (u : i.Compˣ) (a : ℤ) (h0 : (a : ℚ) ≠ 0) :
    (((Idele.principal ℚ (Units.mk0 _ h0) / Idele.single i u : Idele ℚ)
      w.toPlace : w.Comp)) = (a : w.Comp) := by
  rw [div_val, Idele.principal_apply_val, Idele.single_of_ne h, Units.val_one,
    Units.val_mk0, div_one, map_intCast]

private theorem correction (i : Place ℚ) (u : i.Compˣ) (a : ℤ) (h0 : (a : ℚ) ≠ 0)
    (h : ∀ w : FinPlace ℚ, ‖((Idele.principal ℚ (Units.mk0 _ h0) /
      Idele.single i u : Idele ℚ) w.toPlace : w.Comp)‖ = 1)
    (hp : 0 < (a : ℝ) / signpost (Idele.single i u))
    (hne : ∀ w : FinPlace ℚ, w.p.val ∣ N → w.toPlace ≠ i) :
    ((eta χ).localComponent i u : ℂ) = χ a := by
  have s := eta_fits χ _ a h (by simpa [signpost_principal] using hp)
    (by intro w hw; rw [away_val _ _ (hne w hw), sub_self, norm_zero]; positivity)
  rw [map_div, IdeleClass.mk_principal, IdeleClass.mk_single, one_div, map_inv,
    Units.val_inv_eq_inv_val, inv_inj] at s
  exact s

theorem prime_value (u : v.Compˣ) (hu : (u : v.Comp) = v.p.val) (hd : ¬v.p.val ∣ N) :
    ((eta χ).localComponent v.toPlace u : ℂ) = χ v.p.val := by
  have hp := v.p.prop.pos
  rw [← Int.cast_natCast]
  apply correction _ _ _ _ (by positivity)
  · intro w
    by_cases e : w = v
    · subst w
      rw [div_val, Idele.single_same, Idele.principal_apply_val, Units.val_mk0,
        map_intCast, Int.cast_natCast, ← hu, div_self u.ne_zero]
      simp
    · rw [away_val w _ (by simpa using e), Int.cast_natCast, norm_other v w e]
  · rw [signpost_eq, Idele.single_of_ne (by simp), Units.val_one, map_one]
    positivity
  · intro w hw hv
    have : w = v := by simpa using hv
    exact hd (this ▸ hw)

private theorem arch_aux (x : arch.Compˣ) (a : ℤ) (ha : a = 1 ∨ a = -1)
    (hx : 0 < (a : ℝ) / arch.ratCompEquiv x) :
    ((eta χ).localComponent arch.toPlace x : ℂ) = χ a := by
  refine correction _ _ _ _ (by rcases ha with rfl|rfl <;> simp) ?_ ?_ (by simp)
  · intro w
    rw [away_val w _ (by simp)]
    rcases ha with rfl|rfl <;> simp
  · rwa [signpost_eq, Idele.single_same]

theorem arch_value (x : arch.Compˣ) :
    ((eta χ).localComponent arch.toPlace x : ℂ) =
    if arch.ratCompEquiv x < 0 then χ (-1) else 1 := by
  split_ifs with hx
  · rw [arch_aux χ x (-1) (.inr rfl)
      (div_pos_of_neg_of_neg (by norm_num) hx), Int.cast_neg, Int.cast_one]
  · have hn : 0 < arch.ratCompEquiv x :=
      lt_of_le_of_ne (not_lt.mp hx) (Ne.symm (by simp))
    rw [arch_aux χ x 1 (.inl rfl) (div_pos (by norm_num) hn), Int.cast_one, map_one]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet
