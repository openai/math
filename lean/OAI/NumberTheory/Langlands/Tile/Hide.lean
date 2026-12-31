module

public import OAI.NumberTheory.Langlands.Tile.Lines
public import OAI.NumberTheory.Langlands.Tile.Erase
public import OAI.NumberTheory.Langlands.Tile.Peek
public import OAI.NumberTheory.Langlands.BodyCopies
public import OAI.NumberTheory.Langlands.Body.BodyComap
public import OAI.NumberTheory.Langlands.Hide
import OAI.NumberTheory.Langlands.PagesOverlap

/-!
# Tile patches and hiding costs

The canonical tile readings hide the column and row patches at a cost controlled
by the carry loss. The drift of the column patch against the row patch is the
scalar gain in log-volume.
-/

public section

namespace OAI.NumberTheory.Langlands.Tile

open Combinatorics.Langlands LinearAlgebra.Langlands

variable {R P S ι : Type} [CommRing R] [CommRing P] [CommRing S]
  (T : Tile R P S) (c : ι → R)

theorem smul_mem_col {x : R} (hx : x ∈ T.patch) :
    x • c ∈ T.col c := Body.mem_push (colMap c) hx

variable [Finite R]

theorem col_vol_le : (T.col c).vol ≤ Real.log (Nat.card P) + T.loss :=
  (T.patch.vol_push_le _).trans T.patch_vol_le

variable [Fintype ι]

theorem col_err_le : (T.col c).err ≤ 8 * T.loss := by
  apply (T.patch.err_push_le _).trans
  linear_combination 4 * T.patch_err_le

variable {r : ι → R}

theorem row_err_le (hr : PrimitiveVec r) : (T.row r).err ≤ 2 * T.loss := by
  have hr' : Function.Surjective (rowMap r) := hr.surjective
  rw [row, Body.err_comap _ hr']
  exact T.patch_err_le

theorem row_vol_le [Finite P] [Finite S] (hr : PrimitiveVec r) :
    (T.row r).vol ≤ Real.log (Nat.card (ι → R)) - Real.log (Nat.card S) + T.loss := by
  have hr' : Function.Surjective (rowMap r) := hr.surjective
  rw [row, Body.vol_comap _ hr', Nat.card_congr T.equiv, log_card_prod]
  linear_combination T.patch_vol_le

theorem drift_col_row {P' S' : Type} [CommRing P'] [CommRing S']
    (T' : Tile R P' S') (hr : PrimitiveVec r) :
    (T.col c).drift (T'.row r) = T.gain T' (r ⬝ᵥ c) := by
  have hr' : Function.Surjective (rowMap r) := hr.surjective
  rw [row, Body.drift_comap_right _ _ hr', gain]
  congr 1
  apply SetLike.coe_injective
  rw [Body.coe_push, col, Body.coe_push, Body.coe_push, Set.image_image]
  congr 1
  ext x
  change r ⬝ᵥ (x • c) = (r ⬝ᵥ c) * x
  rw [dotProduct_smul, smul_eq_mul, mul_comm]

variable (κ : Type) {c}

omit [Finite R] in
theorem diff_erase_le (hc : PrimitiveVec (T.top ∘ c)) :
    (T.erase κ c).diff ≤ (T.col c).copies κ := by
  rintro _ ⟨x,y,h,rfl⟩
  rw [T.erase_eq κ hc, Expose.erase_same, sub_eq_sub_iff_sub_eq_sub] at h
  rw [h]
  intro k
  change T.sec (T.key c (x k)) • c - T.sec (T.key c (y k)) • c ∈ T.col c
  rw [← sub_smul]
  exact T.smul_mem_col c (T.sub_mem_patch ..)

variable [Finite κ]

theorem erase_hidden [Finite P] (hc : PrimitiveVec (T.top ∘ c)) :
    (T.erase κ c).hidden = Nat.card κ * Real.log (Nat.card P) := by
  rw [← Reading.energy_negPoint', T.energy_erase hc, log_card_fun]

theorem erase_hideCost [Finite P] (hc : PrimitiveVec (T.top ∘ c)) :
    (T.erase κ c).hideCost ((T.col c).copies κ) ≤
      Nat.card κ * (17 * T.loss) := by
  have herr := Body.drift_le_err (T.diff_erase_le κ hc)
  rw [Body.err_copies] at herr
  rw [Reading.hideCost_eq, Body.vol_copies, T.erase_hidden κ hc]
  linear_combination
    2 * herr + 2 * (Nat.card κ : ℝ) * T.col_err_le c + (Nat.card κ : ℝ) * T.col_vol_le c

variable [Finite S]

theorem diff_peek_le (hr : PrimitiveVec (T.tail ∘ r)) :
    (T.peek κ r).diff ≤ (T.row r).copies κ := by
  rintro _ ⟨x, y, h, rfl⟩ k
  rw [T.peek_part κ hr, Partn.same_ofFun] at h
  have hk := congrArg T.inj (congrFun h k)
  unfold peeks at hk
  rw [inj_suf, inj_suf, sub_eq_sub_iff_sub_eq_sub] at hk
  change (x k - y k) ∈ T.row r
  rw [mem_row, dotProduct_sub, hk]
  exact T.sub_mem_patch ..

theorem peek_hideCost [Finite P] (hr : PrimitiveVec r) :
    (T.peek κ r).hideCost ((T.row r).copies κ) ≤
      Nat.card κ * (5 * T.loss) := by
  have hr' : PrimitiveVec (T.tail ∘ r) := hr.map _
  have herr := Body.drift_le_err (T.diff_peek_le κ hr')
  rw [Body.err_copies] at herr
  rw [Reading.hideCost_eq, Body.vol_copies]
  have hmass := (T.peek κ r).mass_add_hidden
  rw [T.peek_mass κ hr', log_card_fun, log_card_fun] at hmass
  linear_combination
    2 * herr + 2 * (Nat.card κ : ℝ) * T.row_err_le hr +
      (Nat.card κ : ℝ) * T.row_vol_le hr - hmass

end OAI.NumberTheory.Langlands.Tile
