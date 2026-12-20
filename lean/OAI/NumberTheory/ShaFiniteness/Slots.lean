module

public import OAI.NumberTheory.ShaFiniteness.Scale
public import OAI.NumberTheory.ShaFiniteness.FS.Menu
public import OAI.NumberTheory.HeckeWeil.Money

/-!
# Activation bands and common target menu
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square

/-- Main activation slot for this scale. -/
def actSlot (q : ℚ) : Stamp where
  a := scale q
  b := scale q * Real.exp 0.1
  pos := scale_pos q
  lt := lt_mul_of_one_lt_right (scale_pos q) (Real.one_lt_exp_iff.mpr (by norm_num))
  t := scale q
  t_pos := scale_pos q
  b_le := by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (scale_pos q).le
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    exact le_trans (by norm_num : (0.1 : ℝ) ≤ 1 - 2⁻¹)
      (Real.one_sub_inv_le_log_of_pos (by norm_num))

variable (q : ℚ)

@[simp] theorem actSlot_a : (actSlot q).a = scale q := rfl

@[simp] theorem actSlot_t : (actSlot q).t = scale q := rfl

@[simp] theorem actSlot_b : (actSlot q).b = scale q * Real.exp 0.1 := rfl

@[simp] theorem actSlot_ell : (actSlot q).ell = 0.1 := by
  rw [Band.ell, actSlot_a, actSlot_b, mul_div_cancel_left₀ _ (scale_pos q).ne', Real.log_exp]

@[simp] theorem actSlot_width : (actSlot q).width = scale q * 0.1 := by
  rw [Stamp.width, actSlot_t, actSlot_ell]

theorem actSlot_nu : (actSlot q).nu = 1 - Real.exp (-0.1) := by
  rw [Stamp.nu, actSlot_t, actSlot_a, actSlot_b, Real.exp_neg]
  have := scale_pos q
  field_simp

theorem actSlot_nu_bounds : 0.05 ≤ (actSlot q).nu ∧ (actSlot q).nu ≤ 0.1 := by
  have h₁ := (actSlot q).inv_b_le_rate
  have h₂ := (actSlot q).rate_le_inv_a
  have hp := scale_pos q
  have hlo : 1 / (2 * scale q) ≤ (actSlot q).rate :=
    (by simpa [one_div] using one_div_le_one_div_of_le (actSlot q).pos' (actSlot q).b_le :
      1 / (2 * scale q) ≤ (actSlot q).b⁻¹).trans h₁
  rw [actSlot_a] at h₂
  rw [← (actSlot q).rate_mul, actSlot_width]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hlo (by positivity))
    apply le_of_eq
    field_simp
    ring
  · apply le_trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
    exact le_of_eq (by field_simp)

/-- Rational thinnings. Also allow larger thicknesses; only countability matters here. -/
def thinSlot (f : ℚ) (hf : 0 < f) : Stamp :=
  { actSlot q with
    t := scale q * f
    t_pos := mul_pos (scale_pos q) (by exact_mod_cast hf) }

theorem thinSlot_thin {f : ℚ} (hf : 0 < f) (h : f ≤ 1) :
    (thinSlot q f hf).Thin (actSlot q) :=
  ⟨rfl, mul_le_of_le_one_right (scale_pos q).le (by exact_mod_cast h)⟩

def targetMenu : Menu :=
  Menu.generated (Set.range fun p : ℚ × {f : ℚ // 0 < f} =>
    thinSlot p.1 p.2 p.2.prop)

theorem targetMenu_countable : (targetMenu : Set Stamp).Countable :=
  Menu.countable_generated (Set.countable_range _)

theorem thinSlot_mem (f : ℚ) (hf : 0 < f) : thinSlot q f hf ∈ targetMenu := by
  apply Menu.subset_generated
  exact ⟨(q,⟨f,hf⟩), rfl⟩

theorem actSlot_mem : actSlot q ∈ targetMenu := by
  rw [show actSlot q = thinSlot q 1 one_pos by
    refine Stamp.ext rfl rfl ?_
    simp [thinSlot]]
  exact thinSlot_mem ..

attribute [money_add actSlot] actSlot_t actSlot_width actSlot_nu_bounds
attribute [money_add scale] scale_pos

end OAI.NumberTheory.ShaFiniteness
