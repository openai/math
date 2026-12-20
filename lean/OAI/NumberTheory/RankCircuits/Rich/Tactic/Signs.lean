module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Arithmetic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

attribute [rich_side] sq_nonneg abs_nonneg add_nonneg mul_nonneg div_nonneg pow_nonneg
  le_max_of_le_left le_max_of_le_right
  zero_lt_one add_pos add_pos_of_pos_of_nonneg add_pos_of_nonneg_of_pos mul_pos div_pos pow_pos
  ne_of_gt
  le_refl
attribute [rich_side low] le_of_lt

attribute [rich_side] Nat.ofNat_pos Nat.cast_nonneg

namespace RichRules

variable {G : Scale} {a b : G.R}

@[rich_side] theorem sub_nn (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.mpr h
@[rich_side] theorem neg_np (h : 0 ≤ a) : -a ≤ 0 := neg_nonpos.mpr h
@[rich_side] theorem neg_nn (h : a ≤ 0) : 0 ≤ -a := neg_nonneg.mpr h
@[rich_side] theorem inv_nn (h : 0 ≤ a) : 0 ≤ a⁻¹ := inv_nonneg.mpr h
@[rich_side] theorem inv_p (h : 0 < a) : 0 < a⁻¹ := inv_pos.mpr h

attribute [rich_side] ne_of_lt le_min

@[rich_side] theorem neg_p (h : a < 0) : 0 < -a := neg_pos.mpr h
@[rich_side] theorem neg_n (h : 0 < a) : -a < 0 := neg_neg_of_pos h
