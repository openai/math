module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.BandLaw

/-!
# Band placements for the fourth corner

The intermediate and return reels can have a narrower width than
the two extra slots. A single factor `P` for mass separations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Real

structure Stops where
  /-- Separation factor for masses -/
  P : ℝ
  /-- Width of intermediate windows -/
  w : ℝ

namespace Stops

variable (o : Stops)

def low (t : ℝ) : Band := ⟨t, o.w, exp (-t) * o.P^(-2:ℤ)⟩

def high (t : ℝ) : Band := ⟨t, o.w, o.P^2⟩

def shim : Band := ⟨1, o.w, o.P⁻¹⟩

def left (z : ℝ) : Band := ⟨-z, 1/10, exp z * o.P⟩

def right (_o : Stops) : Band := ⟨0, 1/10, 1⟩

structure Valid : Prop where
  size : 1 ≤ o.P
  wp : 0 < o.w
  ws : o.w ≤ 1/10

variable {o}

theorem Valid.low (h : o.Valid) (t : ℝ) : (o.low t).Good :=
  ⟨h.wp, h.ws, mul_pos (exp_pos _) (zpow_pos (zero_lt_one.trans_le h.size) _)⟩

theorem Valid.high (h : o.Valid) (t : ℝ) : (o.high t).Good :=
  ⟨h.wp, h.ws, pow_pos (zero_lt_one.trans_le h.size) _⟩

theorem Valid.shim (h : o.Valid) : o.shim.Good :=
  ⟨h.wp, h.ws, inv_pos.mpr (zero_lt_one.trans_le h.size)⟩

theorem Valid.left (h : o.Valid) (z : ℝ) : (o.left z).Good :=
  ⟨show (0:ℝ) < 1/10 by norm_num, le_rfl, mul_pos (exp_pos _) (zero_lt_one.trans_le h.size)⟩

theorem right_good (o : Stops) : o.right.Good :=
  ⟨show (0:ℝ) < 1/10 by norm_num, le_rfl, zero_lt_one⟩

theorem apart_left (o : Stops) {z : ℝ} (hz : 0 ≤ z) :
    Disjoint o.shim.times (o.left z).times := by
  rw [Set.disjoint_left]
  intro t ht ht'
  linarith only [show 1 < t from ht.1, show t ≤ -z + 1/10 from ht'.2, hz]

theorem apart_right (o : Stops) : Disjoint o.shim.times o.right.times := by
  rw [Set.disjoint_left]
  intro t ht ht'
  linarith only [show 1 < t from ht.1, show t ≤ 0 + 1/10 from ht'.2]

theorem low_other (o : Stops) (t : ℝ) : (o.low t).other .low = o.P^(-2:ℤ) := by
  simp only [Band.other,low]
  rw [←mul_assoc,←exp_add]
  simp

theorem left_other (o : Stops) (z : ℝ) : (o.left z).other .low = o.P^(1:ℤ) := by
  simp only [Band.other,left]
  rw [←mul_assoc,←exp_add]
  simp

theorem Valid.ratios (h : o.Valid) {b c : Band}
    {i j : ℤ} (low : b.other .low = o.P^i) (high : c.m = o.P^j)
    (lt : i < j) (len : j-i ≤ 4) (gap : o.P^5 ≤ exp (c.t-b.t)) :
    b.other .low / c.m ≤ o.P⁻¹ ∧ c.other .high / b.m ≤ o.P⁻¹ := by
  have hp := zero_lt_one.trans_le h.size
  constructor
  · rw [low, high, ← zpow_sub₀ hp.ne', ← zpow_neg_one]
    exact zpow_le_zpow_right₀ h.size (by omega)
  · have : c.other .high / b.m = (c.m / b.other .low) / exp (c.t-b.t) := by
      simp only [Band.other, exp_sub, exp_neg]
      field_simp
    rw [this, high, low, ← zpow_sub₀ hp.ne', ← one_div,
      div_le_div_iff₀ (exp_pos _) hp, one_mul, ← zpow_add_one₀ hp.ne']
    exact le_trans (zpow_le_zpow_right₀ h.size (show j-i+1 ≤ (5:ℤ) by omega)) gap

theorem Valid.den (h : o.Valid) {K : Sky} (D : District K) (d : Shot)
    {z : ℝ} (hz : z = delay d) :
    o.P ≤ Band.singleDen D d (o.left z) o.right := by
  have hp := zero_lt_one.trans_le h.size
  have hl : 1/10 ≤ log (d.p.val : ℝ) :=
    (by linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)] : (1:ℝ)/10 ≤ log 2).trans
      (log_le_log (by norm_num) (by exact_mod_cast d.p.property.two_le))
  simp only [Band.singleDen, omega, Stops.left, right, hz, mul_one]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1/10), ← mul_div_assoc _ _ (exp _),
    le_div_iff₀ (exp_pos _)]
  calc
    _ = 1 * (exp (delay d) * o.P) * (1/10) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right D.ge (by positivity))
      hl (by positivity) (mul_nonneg D.pos.le (by positivity))

end Stops

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
