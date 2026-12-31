module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stage
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Funding

/-! Repackage constants in the band cost. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open Angular Tiles Real Filter

/-- Cost constant large enough to absorb a coefficient. -/
def Absorbs (m : ℕ) (C : ℝ) (k : ℕ) : Prop :=
  k ≤ m ∧ C ≤ 2 ^ (m-k)

theorem eventually_absorbs (C : ℝ) (k : ℕ) :
    ∀ᶠ m in atTop, Absorbs m C k := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (k+n)] with m hm
  exact ⟨by omega, h.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

theorem Absorbs.bound {m k : ℕ} {C x : ℝ} (h : Absorbs m C k) (hx : 2 ≤ x) :
    C * x ^ k ≤ x ^ m := calc
  _ ≤ x^(m-k) * x^k :=
    mul_le_mul_of_nonneg_right
      (h.2.trans (pow_le_pow_left₀ (by norm_num) hx _))
      (pow_nonneg (by linarith) _)
  _ = _ := by rw [← pow_add, Nat.sub_add_cancel h.1]

variable {K : Sky} {b : Band} {P : ℝ}

theorem two_le_rate (hb : b.Good) (hP : 0 ≤ P) : 2 ≤ (1+P)/b.w :=
  (le_div_iff₀ hb.wp).mpr (by linarith [hb.ws])

theorem cost_nonneg (s : Side) (hb : b.Good) (m : ℕ) (hP : 0 ≤ P) :
    0 ≤ b.cost s m P :=
  mul_nonneg (hb.vol_pos _).le
    (pow_nonneg (div_nonneg (by linarith) hb.wp.le) _)

/-- Convert a tariff, allowing cost quadratic in resolution. -/
theorem Absorbs.tariff_le (r : Ribbon K) (s : Side)
    {m : ℕ} {C L A : ℝ} (h : Absorbs m (16*C*(A+1)) 3) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hb : b.Good) (hP : 0 ≤ P) (hL : L ≤ A*(1+P)^2) :
    4 * tariff r s b L C ≤ b.cost s m P := by
  set x := (1+P)/b.w
  have hx := two_le_rate hb hP
  have hx1 : 1 ≤ x := one_le_two.trans hx
  have hw : b.w⁻¹ ≤ x := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) hb.wp.le
  have hl : L - log b.w ≤ (A+1)*x^2 := by
    rw [add_mul, one_mul]
    refine add_le_add (hL.trans ?_) ?_
    · gcongr
      exact le_div_self (by linarith) hb.wp (hb.ws.trans (by norm_num))
    · rw [← log_inv]
      exact (log_le_self (inv_nonneg.mpr hb.wp.le)).trans
        (hw.trans (le_self_pow₀ hx1 (by decide)))
  have hw' := hb.wp
  have hv := hb.vol_pos s
  calc
    _ ≤ 4 * (r.D.factor^2 * C * (((A+1)*x^2) * b.w⁻¹) * b.vol s) := by
      unfold tariff; gcongr
    _ ≤ 4 * ((2:ℝ)^2 * C * (((A+1)*x^2) * x) * b.vol s) := by
      have := r.D.pos
      gcongr
      exact r.D.le
    _ = b.vol s * ((16*C*(A+1))*x^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.bound hx) hv.le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
