module
public import OAI.Yamabe.Monopole.TorusTorsion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace OAI

/-!
# Character identities
-/

public section
noncomputable section
namespace Yamabe.Monopole

open Real

theorem turns_exp_eq_one {t : ℝ} : fourierChar t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [fourierChar_apply', Circle.exp_eq_one]
  apply exists_congr; intro n
  rw [mul_comm (n : ℝ), mul_right_inj' (by positivity)]

theorem turns_exp_eq_iff {t s : ℝ} : fourierChar t = fourierChar s ↔ ∃ n : ℤ, t - s = n := by
  rw [← turns_exp_eq_one, AddChar.map_sub_eq_div, div_eq_one]

theorem turns_exp_surj : Function.Surjective fourierChar := fun y => by
  rcases Circle.exp_surjective y with ⟨t, rfl⟩
  refine ⟨t / (2 * π), ?_⟩
  rw [fourierChar_apply', mul_div_cancel₀ _ (by positivity)]

theorem TorusAngles.diag_apply (t : TorusAngles) (i) : t.diag i = fourierChar (t i) := rfl

theorem TorusAngles.diag_add (t s : TorusAngles) : (t + s).diag = t.diag * s.diag :=
  funext fun _ => AddChar.map_add_eq_mul ..

theorem TorusAngles.diag_neg (t : TorusAngles) : (-t).diag = t.diag⁻¹ :=
  funext fun _ => AddChar.map_neg_eq_inv ..

theorem TorusAngles.diag_zero : (0 : TorusAngles).diag = 1 :=
  funext fun _ => AddChar.map_zero_eq_one ..

theorem TorusAngles.diag_zsmul (t : TorusAngles) (n : ℤ) : (n • t).diag = t.diag ^ n :=
  funext fun _ => AddChar.map_zsmul_eq_zpow ..

theorem TorusAngles.diag_nsmul (t : TorusAngles) (n : ℕ) : (n • t).diag = t.diag ^ n :=
  funext fun _ => AddChar.map_nsmul_eq_pow ..

theorem TorusAngles.diag_sub (t s : TorusAngles) : (t - s).diag = t.diag / s.diag :=
  funext fun _ => AddChar.map_sub_eq_div ..

theorem TorusAngles.diag_eq_iff {t s : TorusAngles} :
    t.diag = s.diag ↔ ∀ i, ∃ n : ℤ, t i - s i = n := by
  rw [funext_iff]
  simp only [TorusAngles.diag_apply, turns_exp_eq_iff]

theorem TorusAngles.diag_surjective : Function.Surjective TorusAngles.diag := by
  intro d
  choose t ht using fun i => turns_exp_surj (d i)
  exact ⟨t, funext ht⟩

theorem TorusAngles.pairing_apply (w) (t : TorusAngles) :
    TorusAngles.pairing w t = ∑ i, w i * t i := by simp [TorusAngles.pairing]

theorem DiagonalTorus.pairing_apply (w) (d : DiagonalTorus) :
    DiagonalTorus.pairing w d = ∏ i, d i ^ w i := by simp [DiagonalTorus.pairing]

theorem DiagonalTorus.pairing_diag (w) (t : TorusAngles) :
    DiagonalTorus.pairing w t.diag = fourierChar (TorusAngles.pairing w t) := by
  rw [DiagonalTorus.pairing_apply, TorusAngles.pairing_apply]
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_empty, mul_one, add_zero, ← zsmul_eq_mul, AddChar.map_add_eq_mul,
    AddChar.map_zsmul_eq_zpow, TorusAngles.diag_apply]

namespace Weight

theorem eval_apply (w : Weight) (t : TorusAngles) :
    w.eval t = ∑ i, w.coeff i * t i := TorusAngles.pairing_apply _ _

theorem char_apply (w : Weight) (d : DiagonalTorus) :
    w.char d = ∏ i, d i ^ w.coeff i := DiagonalTorus.pairing_apply _ _

theorem char_diag (w : Weight) (t : TorusAngles) :
    w.char t.diag = fourierChar (w.eval t) := DiagonalTorus.pairing_diag _ _

theorem flip_flip (w : Weight) : w.flip.flip = w := by
  revert w; decide +kernel

theorem coeff_flip (w : Weight) : w.flip.coeff = - w.coeff := by
  funext i; revert w i; decide +kernel

theorem eval_flip (w : Weight) : w.flip.eval = - w.eval := by
  apply ContinuousLinearMap.ext; intro t
  simp only [neg_apply, eval_apply, coeff_flip, Pi.neg_apply, Int.cast_neg,
    neg_mul, Finset.sum_neg_distrib]

theorem char_flip (w : Weight) : w.flip.char = w.char⁻¹ := by
  apply MonoidHom.ext; intro d
  simp only [MonoidHom.inv_apply, char_apply, coeff_flip, Pi.neg_apply, zpow_neg,
    Finset.prod_inv_distrib]

end Weight

namespace Axis

theorem eval_apply (w : Axis) (t : TorusAngles) :
    w.eval t = ∑ i, w.coeff i * t i := TorusAngles.pairing_apply _ _

theorem char_apply (w : Axis) (d : DiagonalTorus) :
    w.char d = ∏ i, d i ^ w.coeff i := DiagonalTorus.pairing_apply _ _

theorem char_diag (w : Axis) (t : TorusAngles) :
    w.char t.diag = fourierChar (w.eval t) := DiagonalTorus.pairing_diag _ _

theorem flip_flip (w : Axis) : w.flip.flip = w := by
  revert w; decide +kernel

theorem coeff_flip (w : Axis) : w.flip.coeff = - w.coeff := by
  funext i; revert w i; decide +kernel

theorem eval_flip (w : Axis) : w.flip.eval = - w.eval := by
  apply ContinuousLinearMap.ext; intro t
  simp only [neg_apply, eval_apply, coeff_flip, Pi.neg_apply, Int.cast_neg,
    neg_mul, Finset.sum_neg_distrib]

theorem char_flip (w : Axis) : w.flip.char = w.char⁻¹ := by
  apply MonoidHom.ext; intro d
  simp only [MonoidHom.inv_apply, char_apply, coeff_flip, Pi.neg_apply, zpow_neg,
    Finset.prod_inv_distrib]

end Axis

theorem TorusAngles.mem_roots_iff {t : TorusAngles} {i : Fin 3} :
    i ∈ t.roots ↔ t.diag i.castSucc ^ 2 = 1 := by
  rw [mem_roots, TorusAngles.diag_apply, ← turns_exp_eq_one, two_mul, AddChar.map_add_eq_mul, pow_two]

theorem TorusAngles.mem_res_iff {t : TorusAngles} {w : Weight} :
    w ∈ t.res ↔ w.char t.diag = 1 := by
  rw [mem_res, Weight.char_diag, turns_exp_eq_one]

theorem TorusAngles.flip_mem_res {t : TorusAngles} {w : Weight} :
    w.flip ∈ t.res ↔ w ∈ t.res := by
  rw [mem_res_iff, Weight.char_flip, MonoidHom.inv_apply, inv_eq_one, mem_res_iff]

theorem Weight.flip_ne_self (w : Weight) : w.flip ≠ w := by
  revert w; decide +kernel

namespace Axis

theorem eval_inl (i h : Fin 3) (t : TorusAngles) :
    Axis.eval (.inl (i,h)) t = ![0,2,-2] h * t i.castSucc := by
  rw [eval_apply, Finset.sum_eq_single_of_mem i.castSucc (Finset.mem_univ _)]
  · fin_cases h <;> simp [Axis.coeff]
  · intro j _ hj; simp [Axis.coeff, hj]

theorem eval_inr (t : TorusAngles) : Axis.eval (.inr ()) t = 0 := by
  simp [eval_apply, Axis.coeff]

theorem char_inl (i h : Fin 3) (d : DiagonalTorus) :
    Axis.char (.inl (i,h)) d = d i.castSucc ^ (![0,2,-2] h : ℤ) := by
  rw [char_apply, Finset.prod_eq_single_of_mem i.castSucc (Finset.mem_univ _)]
  · simp [Axis.coeff]
  · intro j _ hj; simp [Axis.coeff, hj]

theorem char_inr (d : DiagonalTorus) : Axis.char (.inr ()) d = 1 := by
  simp [char_apply, Axis.coeff]

theorem char_diag_inl_eq_one (i h : Fin 3) (t : TorusAngles) :
    Axis.char (.inl (i,h)) t.diag = 1 ↔ h = 0 ∨ i ∈ t.roots := by
  rw [char_inl, TorusAngles.mem_roots_iff]
  fin_cases h <;> simp [zpow_ofNat]

end Axis

end Yamabe.Monopole

end

end

end OAI
