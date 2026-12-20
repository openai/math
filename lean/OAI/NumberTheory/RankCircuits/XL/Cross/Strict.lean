module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Arc
public import OAI.NumberTheory.RankCircuits.XL.Cross.Box
public import OAI.NumberTheory.RankCircuits.XL.Classic.Tile

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

section

variable (R : Type*) [CommRing R]

/-- Rearrange entries, taking determinant to the dot product. -/
def pack : Mat R ≃ₗ[R] (Fin 4 → R) where
  toFun M := ![M 0 0, M 1 1, M 1 0, -M 0 1]
  map_add' M N := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r M := by ext i; fin_cases i <;> simp
  invFun x := !![x 0, -x 3; x 2, x 1]
  left_inv M := by ext i j; fin_cases i <;> fin_cases j <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

variable {R} (M : Mat R)

@[simp] theorem pack0 : pack R M 0 = M 0 0 := rfl
@[simp] theorem pack1 : pack R M 1 = M 1 1 := rfl
@[simp] theorem pack2 : pack R M 2 = M 1 0 := rfl
@[simp] theorem pack3 : pack R M 3 = -M 0 1 := rfl

theorem norm_pack :
    pack R M 0 * pack R M 1 + pack R M 2 * pack R M 3 = M.det := by
  simp [Matrix.det_fin_two]
  ring

end

open Classic

theorem det_of_tile {M : Mat ℤ} {n : ℕ} (h : pack ℤ M ∈ tiles n) :
    M.det = n := (norm_pack M).symm.trans (mem_tiles.mp h).2.2

private theorem arc_ratio_pos (a c : ℤ) :
    Arc o₀ (ratio (a : ℚ) c) ∞ ↔ 0 < a * c := by
  rcases eq_or_ne c 0 with rfl|h
  · simp
  rw [← arc_rot, ratio_ne_zero _ (by exact_mod_cast h), arc_infty,
    div_pos_iff, ← mul_pos_iff]
  norm_cast

private theorem arc_ratio_neg (a c : ℤ) :
    Arc ∞ (ratio (a : ℚ) c) o₀ ↔ a * c < 0 := by
  rcases eq_or_ne c 0 with rfl|h
  · simp
  rw [ratio_ne_zero _ (by exact_mod_cast h), arc_infty, ← neg_pos, ← neg_div,
    div_pos_iff, ← mul_pos_iff, neg_mul, neg_pos]
  norm_cast

private theorem quadrants {a b c d : ℤ} (h : 0 < a*d - b*c) :
    (b*d < 0 ∧ 0 < a*c ∨ a*c < 0 ∧ 0 < b*d) ↔
      0 < a*d ∧ 0 < c*(-b) := by
  rw [and_comm, ← mul_neg_iff, show a*c*(b*d) = a*d*(b*c) by ring,
      mul_neg_iff, mul_neg, mul_comm c b, neg_pos]
  exact or_iff_left (by rintro ⟨i,j⟩; omega)

theorem link_tile (A : Box) :
    link (A.q • o₀) (A.q • (∞ : P)) o₀ ∞ ≠ 0 ↔ pack ℤ A.mat ∈ tiles A.det := by
  rw [mem_tiles, norm_pack, A.det_mat, and_iff_left rfl,
    link_ne_zero, QG.smul_zero, QG.smul_infty]
  simp only [Box.qa, Box.qb, Box.qc, Box.qd, arc_ratio_neg, arc_ratio_pos]
  exact quadrants (by rw [← Matrix.det_fin_two]; exact A.pos)

theorem link_sign {A : Box} (h : pack ℤ A.mat ∈ tiles A.det) :
    link (A.q • o₀) (A.q • (∞ : P)) o₀ ∞ = Classic.sign (pack ℤ A.mat) := by
  rw [Classic.sign, pack0, pack2, ← Int.sign_mul]
  rcases link_ne_zero.mp ((link_tile A).mpr h) with ⟨i,j⟩|⟨i,j⟩
  · rw [link_one i j]
    rw [QG.smul_infty, Box.qa, Box.qc, arc_ratio_pos] at j
    exact (Int.sign_eq_one_of_pos j).symm
  · rw [link_left_swap, link_one i j]
    rw [QG.smul_infty, Box.qa, Box.qc, arc_ratio_neg] at i
    exact (Int.sign_eq_neg_one_of_neg i).symm

@[simp] theorem scale_smul (n : ℕ) (h) (x : P) :
    (Box.scale n h).q • x = x := by simp [Box.q_scale]

@[simp] theorem adj_smul (A : Box) (x : P) :
    A.adj.q • (A.q • x) = x := by
  rw [← mul_smul, ← map_mul, Box.adj_mul, scale_smul]

/-- Both ends of an integral frame. -/
theorem box_frame {x y : P} (h : x ≠ y) :
    ∃ D : Box, D.q • o₀ = x ∧ D.q • (∞ : P) = y := by
  obtain ⟨γ, rfl⟩ := exists_sgQ_infty y
  obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp
    (show (sgQ γ)⁻¹ • x ≠ ∞ from fun e => h ((inv_smul_eq_iff ..).mp e))
  let A : Box := ⟨!![1, u.num; 0, u.den], by
    rw [Matrix.det_fin_two_of, mul_zero, one_mul, sub_zero]
    exact_mod_cast u.den_pos⟩
  have hx : A.q • o₀ = (u : P) := by
    rw [QG.smul_zero]
    change ratio (u.num : ℚ) (u.den : ℤ) = _
    rw [Int.cast_natCast, ratio_ne_zero _ (by exact_mod_cast u.den_ne_zero), Rat.num_div_den]
  have hy : A.q • (∞ : P) = ∞ := by simp [A]
  exact ⟨Box.sd γ * A, by rw [map_mul, mul_smul, Box.q_sd, hx, hu, smul_inv_smul],
    by rw [map_mul, mul_smul, Box.q_sd, hy]⟩

/-- Finiteness at any chord pair. Strictness is essential. -/
theorem finite_box_links (m : ℕ) (x y a b : P) :
    {A : Box | A.det = m ∧ link (A.q • x) (A.q • y) a b ≠ 0}.Finite := by
  rcases eq_or_ne x y with rfl|h
  · simp
  rcases eq_or_ne a b with rfl|i
  · simp
  obtain ⟨D, rfl, rfl⟩ := box_frame h
  obtain ⟨E, rfl, rfl⟩ := box_frame i
  -- Straighten both chords. We are left with the single matrix
  -- E★ A D of known determinant, and the crossing picks out a tile.
  let f (A : Box) := pack ℤ (E.adj * (A * D)).mat
  have hf : Function.Injective f := by
    intro A B he
    exact mul_right_cancel (mul_left_cancel (Box.ext ((pack ℤ).injective he)))
  apply ((tiles (E.det * (m * D.det))).finite_toSet.preimage hf.injOn).subset
  rintro A ⟨hA, hl⟩
  have e : (E.adj * (A * D)).det = E.det * (m * D.det) := by simp [hA]
  rw [← link_map E.adj.q, adj_smul, adj_smul] at hl
  change pack ℤ _ ∈ tiles _
  rw [← e, ← link_tile]
  simp only [map_mul, mul_smul]
  exact hl

theorem finite_links (x y a b : P) :
    {γ : SG | link (sgQ γ • x) (sgQ γ • y) a b ≠ 0}.Finite := by
  apply ((finite_box_links 1 x y a b).preimage Box.sd_injective.injOn).subset
  intro γ h
  exact ⟨Box.det_sd _, h⟩

end OAI.NumberTheory.RankCircuits.XL.Cross
