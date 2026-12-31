module

public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Analysis.Quaternion
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The unit quaternions

Core group model for `SU(2)`. This model keeps the real Lie theory simple.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands
open Metric
open scoped Quaternion

/-- The compact group SU(2), as the sphere of unit quaternions. -/
def SU2 : Type := sphere (0 : ℍ) 1
deriving Group, MetricSpace

namespace SU2

instance : IsTopologicalGroup SU2 := inferInstanceAs (IsTopologicalGroup (sphere _ _))
instance : CompactSpace SU2 := inferInstanceAs (CompactSpace (sphere _ _))
instance : MeasurableSpace SU2 := borel _
instance : BorelSpace SU2 := ⟨rfl⟩
instance : HasDistribNeg SU2 := inferInstanceAs (HasDistribNeg (sphere _ _))
instance : ContinuousNeg SU2 := inferInstanceAs (ContinuousNeg (sphere _ _))

instance : CoeOut SU2 ℍ := subtypeCoe

variable {u v : SU2}

@[ext] lemma ext (h : (u : ℍ) = v) : u = v := Subtype.ext h

lemma coe_injective : Function.Injective ((↑) : SU2 → ℍ) := fun _ _ h => ext h

@[simp, norm_cast] lemma coe_inj : (u : ℍ) = v ↔ u = v := coe_injective.eq_iff

variable (u v)

@[simp, norm_cast] lemma coe_one : ((1 : SU2) : ℍ) = 1 := rfl
@[simp, norm_cast] lemma coe_mul : ↑(u * v) = (u : ℍ) * v := rfl
@[simp, norm_cast] lemma coe_inv : ↑u⁻¹ = (u : ℍ)⁻¹ := rfl
@[simp, norm_cast] lemma coe_div : ↑(u / v) = (u : ℍ) / v := rfl
@[simp, norm_cast] lemma coe_pow (n : ℕ) : ↑(u ^ n) = (u : ℍ) ^ n := rfl
@[simp, norm_cast] lemma coe_zpow (n : ℤ) : ↑(u ^ n) = (u : ℍ) ^ n := rfl
@[simp, norm_cast] lemma coe_neg : ↑(-u) = -(u : ℍ) := rfl

@[simp] lemma norm_coe : ‖(u : ℍ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2

@[simp] lemma coe_ne_zero : (u : ℍ) ≠ 0 := ne_zero_of_mem_unit_sphere u

lemma isEmbedding_coe : Topology.IsEmbedding ((↑) : SU2 → ℍ) := .subtypeVal

@[continuity, fun_prop] lemma continuous_coe : Continuous ((↑) : SU2 → ℍ) :=
  isEmbedding_coe.continuous

/-- Quaternion real part (half trace). -/
def re (u : SU2) : ℝ := (u : ℍ).re

@[continuity, fun_prop] lemma continuous_re : Continuous re :=
  Quaternion.continuous_re.comp continuous_coe

@[simp] lemma neg_ne_self : -u ≠ u := by
  intro h
  have h' := congrArg (· * u⁻¹) h
  simp only [neg_mul, mul_inv_cancel] at h'
  have h'' : -(1 : ℝ) = 1 := congrArg re h'
  norm_num at h''

instance : Nontrivial SU2 := ⟨-1, 1, neg_ne_self 1⟩

@[simp] lemma normSq_coe : Quaternion.normSq (u : ℍ) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, norm_coe, mul_one]

lemma of_normSq {x : ℍ} (hx : Quaternion.normSq x = 1) : x ∈ sphere (0 : ℍ) 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at hx
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg x]

lemma coe_inv_eq_star : ((u⁻¹ : SU2) : ℍ) = star (u : ℍ) := by
  rw [coe_inv]
  apply inv_eq_of_mul_eq_one_right
  rw [Quaternion.self_mul_star, normSq_coe, Quaternion.coe_one]

@[simp] lemma re_one : re 1 = 1 := rfl

@[simp] lemma re_neg : (-u).re = -u.re := rfl

@[simp] lemma re_inv : u⁻¹.re = u.re := by
  simp only [re, coe_inv_eq_star, Quaternion.re_star]

lemma re_mul_comm : (u * v).re = (v * u).re := by
  simp only [re, coe_mul, Quaternion.re_mul]
  ring

@[simp] lemma re_conj : (v * u * v⁻¹).re = u.re := by
  rw [re_mul_comm, inv_mul_cancel_left]

lemma abs_re_le : |u.re| ≤ 1 := by
  have h := u.normSq_coe
  rw [Quaternion.normSq_def'] at h
  rw [abs_le]
  unfold re
  constructor <;> nlinarith

lemma re_le : u.re ≤ 1 := le_trans (le_abs_self _) u.abs_re_le

lemma neg_le_re : -1 ≤ u.re := (abs_le.mp u.abs_re_le).1

lemma norm_sub_one_sq : ‖(u : ℍ) - 1‖ ^ 2 = 2 - 2 * u.re := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, sub_eq_add_neg,
    Quaternion.normSq_add, normSq_coe, Quaternion.normSq_neg, map_one, star_neg,
    star_one, mul_neg_one, Quaternion.re_neg]
  unfold re
  ring

@[simp] lemma re_eq_one : u.re = 1 ↔ u = 1 := by
  constructor
  · intro h
    have h' := u.norm_sub_one_sq
    rw [h, mul_one, sub_self, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h'
    exact ext h'
  · rintro rfl
    exact re_one

end SU2
end OAI.NumberTheory.Langlands
