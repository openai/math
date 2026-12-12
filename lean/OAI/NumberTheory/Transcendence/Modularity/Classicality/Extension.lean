module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Multiplier
import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeExtend
import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp

/-!
# Adelic extension, multiplier normalization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular GLAd GLQr
open scoped MatrixGroups

theorem sl_cov_iff (γ : SL(2, ℤ)) (f g : ℍ → ℂ) (k : ℕ) :
    (∀ z : ℍ, f (γ • z) = denom γ z ^ k * g z) ↔ g = f ∣[(k:ℤ)] γ := by
  rw [funext_iff]
  refine forall_congr' fun z => ?_
  rw [SL_slash_apply, zpow_neg, zpow_natCast,
    eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (denom_ne_zero _ z)), eq_comm, mul_comm]

theorem Multiplier.Extension.assemblyStep : Extension where
  upper := exists_upper
  extend k F hs hr hf := by
    have cov (γ : SL(2, ℤ)) (x y : K) (e : y.val = ad (sl γ) * x.val) :
        F y = F x ∣[(k:ℤ)] γ⁻¹ := by
      rw [(sl_cov_iff ..).mp (hf γ x y e), ← SlashAction.slash_mul, mul_inv_cancel,
        SlashAction.slash_one]
    obtain ⟨v,sv,fv,ev⟩ := A.extendFun k F hs cov
    let f g := ((detAbs g).val : ℂ)⁻¹ • v g
    have e (x : K) : f x.val = F x := by simp [f, detAbs_K x.property, ev]
    have s (γ : GLQr) (g : GLAd) (z : ℍ) :
        f (ad γ * g) (real γ • z) = denom (real γ) z ^ k * f g z := by
      unfold f
      rw [map_mul, detAbs_ad, fv, real_eq_toReal, Pi.smul_apply, Pi.smul_apply,
        slash_adj_apply γ.property, zpow_natCast]
      have hd : (γ.val.det.val : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr γ.val.det.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Rat.cast_mul, Rat.cast_inv,
        mul_inv_rev, inv_inv, smul_eq_mul]
      field_simp
    refine ⟨f, ⟨lc_detAbs.comp₂ sv (fun d w => (d.val:ℂ)⁻¹ • w), s, fun g => ?_⟩, e⟩
    obtain ⟨γ,h,hg⟩ := exists_upper g
    rw [Multiplier.pull_upper s h g, e ⟨_,hg⟩]
    exact ((hr _).affine _ (slope_pos h) _ _ (smul_upper h)).smul _

end OAI.NumberTheory.Transcendence.Modularity
