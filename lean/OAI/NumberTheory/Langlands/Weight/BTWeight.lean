module

public import OAI.NumberTheory.Langlands.Weight.RankedWeight
public import OAI.NumberTheory.Langlands.BTDefs
public import OAI.Geometry.Langlands.BTCone.ConeDefs
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Rescaling mass of a BT lattice

`Weight c X` has its BT metric scaled by `√c`. Used e.g. when making
a local metric system out of generic flags: to move from total units
to probability units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Weight

open Geometry.Langlands
open MeasureTheory

variable {c : PosReal} {X : Type*}

instance [Zero X] : Zero (Weight c X) := ⟨⟨0⟩⟩

@[simp] theorem val_zero [Zero X] : (0 : Weight c X).val = 0 := rfl

variable [Lattice X] [Ranked X] [BT X]

instance : BT (Weight c X) where
  mass := c * BT.mass X
  mass_nonneg := mul_nonneg c.property.le BT.mass_nonneg
  shift x t := ⟨shift x.val t⟩
  shift_zero x := Weight.ext (shift_zero x.val)
  shift_shift x s t := Weight.ext (shift_shift x.val s t)
  shift_mono h h' := shift_mono (val_le.mpr h) h'
  rk_shift x t := by simp only [rk_def, rk_shift, mul_add, mul_assoc]
  integrable_gap x y := by
    simp only [gap_eq_mul]; exact (BT.integrable_gap x.val y.val).const_mul _

@[simp] theorem mass_eq : BT.mass (Weight c X) = c * BT.mass X := rfl

@[simp] theorem val_shift (x : Weight c X) (t : ℝ) :
    (shift x t).val = shift x.val t := rfl

theorem d₂_eq (x y : Weight c X) :
    d₂ x y = √(c : ℝ) * d₂ x.val y.val := by
  simp only [d₂, gap_eq_mul, val_shift,
    integral_const_mul, ← mul_add]
  rw [mul_left_comm 2, Real.sqrt_mul c.property.le]

variable [MetricSpace X] [BTMetric X]

instance : MetricSpace (Weight c X) where
  dist x y := d₂ x y
  dist_self x := by rw [d₂_eq, ← dist_eq_d₂, dist_self, mul_zero]
  dist_comm x y := by rw [d₂_eq, d₂_eq y x, ← dist_eq_d₂, ← dist_eq_d₂, dist_comm]
  dist_triangle x y z := by
    simp only [d₂_eq]
    rw [← dist_eq_d₂, ← dist_eq_d₂, ← dist_eq_d₂, ← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle ..) (Real.sqrt_nonneg _)
  eq_of_dist_eq_zero h := by
    rw [d₂_eq, ← dist_eq_d₂] at h
    exact Weight.ext (dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (Real.sqrt_pos.mpr c.property).ne'))

instance : BTMetric (Weight c X) := ⟨fun _ _ => rfl⟩

theorem dist_eq (x y : Weight c X) :
    dist x y = √(c : ℝ) * dist x.val y.val := by
  rw [dist_eq_d₂, d₂_eq, ← dist_eq_d₂]

theorem dist_val_of_one (x y : Weight c X) (h : c = 1) :
    dist x.val y.val = dist x y := by
  rw [dist_eq x y]
  have hc : (c : ℝ) = 1 := h ▸ rfl
  rw [hc, Real.sqrt_one, one_mul]

@[simp] theorem dist_sq (x y : Weight c X) :
    dist x y ^ 2 = c * dist x.val y.val ^ 2 := by
  rw [dist_eq, mul_pow, Real.sq_sqrt c.property.le]

theorem uniformContinuous_mk :
    UniformContinuous (Weight.mk : X → Weight c X) := by
  apply LipschitzWith.uniformContinuous (K := NNReal.mk _ (Real.sqrt_nonneg (c : ℝ)))
  exact LipschitzWith.of_dist_le_mul fun _ _ => (dist_eq ..).le

theorem uniformContinuous_val :
    UniformContinuous (Weight.val : Weight c X → X) := by
  have h := Real.sqrt_pos.mpr c.property
  apply LipschitzWith.uniformContinuous (K := NNReal.mk _ (inv_nonneg.mpr h.le))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_mk, dist_eq x y, inv_mul_cancel_left₀ h.ne']

def valUniformEquiv : Weight c X ≃ᵤ X where
  toEquiv := valOrderIso.toEquiv
  uniformContinuous_toFun := uniformContinuous_val
  uniformContinuous_invFun := uniformContinuous_mk

instance [CompleteSpace X] : CompleteSpace (Weight c X) :=
  valUniformEquiv.completeSpace_iff.mpr inferInstance

private theorem lift_comparison {x y : Weight c X} {t : ℝ} {p : X}
    (h : IsComparisonPoint x.val y.val t p) :
    IsComparisonPoint x y t ⟨p⟩ := by
  intro z
  simp only [dist_sq]
  have hc := c.property
  linear_combination (c : ℝ) * h z.val

instance [CAT0 X] : CAT0 (Weight c X) where
  comparison x y t ht ht' := by
    obtain ⟨p,h⟩ := CAT0.comparison x.val y.val t ht ht'
    exact ⟨⟨p⟩, lift_comparison h⟩

@[simp] theorem val_interp [CAT0 X] (x y : Weight c X) (t : ℝ) :
    (interp x y t).val = interp x.val y.val t := by
  let s := max 0 (min t 1)
  have hs : 0 ≤ s := le_max_left ..
  have hs' : s ≤ 1 := max_le zero_le_one (min_le_right ..)
  have e := (lift_comparison (comparison_interp x.val y.val hs hs')).eq hs hs'
  simpa only [s, interp_clamp] using congrArg Weight.val e.symm

variable [Zero X]

@[simp] theorem pairing_eq (x y : Weight c X) : pairing x y = c * pairing x.val y.val := by
  simp only [pairing, dist_sq, val_zero]
  ring

private theorem lift_radial {x : Weight c X} {t : ℝ} {p : X}
    (h : IsRadialPoint x.val t p) : IsRadialPoint x t ⟨p⟩ := by
  simp [IsRadialPoint, dist_eq, h.1, h.2, mul_left_comm]

instance [CAT0Cone X] : CAT0Cone (Weight c X) where
  similar x y t ht ht' := by
    simp only [dist_eq, val_interp, val_zero, CAT0Cone.similar _ _ _ ht ht']
    ring
  radial x t ht := by
    obtain ⟨p,h⟩ := CAT0Cone.radial x.val t ht
    exact ⟨⟨p⟩, lift_radial h⟩

@[simp] theorem val_dilate [CAT0Cone X] (x : Weight c X) (t : ℝ) :
    (dilate t x).val = dilate t x.val := by
  have hs := le_max_right t 0
  have e := (lift_radial (isRadialPoint_dilate x.val hs)).eq hs
  simpa only [dilate_clamp] using congrArg Weight.val e.symm

instance [BTCone X] : BTCone (Weight c X) where
  dilate_mono t x y h := by
    rw [← val_le, val_dilate, val_dilate]
    exact BTCone.dilate_mono _ (val_le.mpr h)

end OAI.NumberTheory.Langlands.Weight

