module

public import OAI.NumberTheory.Langlands.Tile.Cross
import OAI.NumberTheory.Langlands.ErasePairing

public section

namespace OAI.NumberTheory.Langlands.Tile

open Combinatorics.Langlands

universe u

theorem cross_of_twoChain (hp : TwoChainPages) : ∃ C, 0 < C ∧ Cross.{u} C := by
  refine ⟨relabelConst, relabelConst_pos, ?_⟩
  intro R P S P' S' ι κ _ _ _ _ _ _ _ _ _ _ _ _ X _ _ _ b low high c r h hc hr k d
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have h₁ := mul_nonneg hk low.loss_nonneg
  have h₂ := mul_nonneg hk high.loss_nonneg
  have hd0 := zero_le_one.trans (one_le_digitLoss (κ → ι → R))
  have hd : digitLoss (κ → ι → R) ≤ d := by
    unfold d
    linear_combination h₁ + h₂
  have hl : k * low.loss ≤ d := by
    unfold d
    linear_combination h₂ + hd0
  rw [mul_assoc, ← low.drift_col_row c high hr]
  change |pairing _ _ + b.rate * (Nat.card κ * (low.col c).drift (high.row r))| ≤ _
  rw [← Body.drift_copies]
  refine low.pairing_erase hp h hc hd hl ((high.peek_hideCost κ hr).trans ?_)
  change k * _ ≤ _
  unfold d
  linear_combination 17 * hd0 + 17 * h₁ + 12 * h₂

end OAI.NumberTheory.Langlands.Tile
