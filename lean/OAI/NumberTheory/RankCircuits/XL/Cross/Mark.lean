module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Strict

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Classic

/-- Diagonal marker D. -/
def diagonal : Box :=
  ⟨!![1,-1;1,1], by norm_num [Matrix.det_fin_two_of]⟩

@[simp] theorem diagonal_det : diagonal.det = 2 := by
  apply Int.ofNat_inj.mp
  rw [← Box.det_mat]
  norm_num [diagonal, Matrix.det_fin_two_of]

theorem diagonal_zero : diagonal.q • o₀ = o₋ := by
  rw [QG.smul_zero, Box.qb, Box.qd]
  simp [diagonal]

theorem diagonal_infty : diagonal.q • (∞ : P) = o₁ := by
  rw [QG.smul_infty, Box.qa, Box.qc]
  simp [diagonal]

theorem diagonal_adjugate :
    diagonal.mat * diagonal.adj.mat = (2 : ℕ) • (1 : Mat ℤ) := by
  rw [← Box.mat_mul, Box.mul_adj, Box.mat_scale, diagonal_det]

theorem adjugate_diagonal :
    diagonal.adj.mat * diagonal.mat = (2 : ℕ) • (1 : Mat ℤ) := by
  rw [← Box.mat_mul, Box.adj_mul, Box.mat_scale, diagonal_det]

def mark : Mat ℤ →ₗ[ℤ] (Fin 4 → ℤ) where
  toFun M := pack ℤ (M * diagonal.mat)
  map_add' _ _ := by rw [add_mul, map_add]
  map_smul' _ _ := by rw [smul_mul_assoc, map_smul]; rfl

theorem mark_apply (M : Mat ℤ) : mark M = pack ℤ (M * diagonal.mat) := rfl

theorem mark_box (A : Box) : mark A.mat = pack ℤ (A * diagonal).mat := by
  rw [mark_apply, Box.mat_mul]

/-! ## Reading in characteristic zero -/

variable (K : Type*) [Field K]

def unmark : (Fin 4 → K) →ₗ[K] Mat K where
  toFun x := (pack K).symm x * ((2 : K)⁻¹ • ink K diagonal.adj.mat)
  map_add' _ _ := by rw [map_add, add_mul]
  map_smul' _ _ := by rw [map_smul, smul_mul_assoc]; rfl

theorem pack_ink (K : Type*) [CommRing K] (M : Mat ℤ) :
    pack K (ink K M) = fun i => (pack ℤ M i : K) := by
  funext i
  fin_cases i <;> simp

theorem unmark_mark [CharZero K] (M : Mat ℤ) :
    unmark K (fun i => (mark M i : K)) = ink K M := by
  rw [mark_apply, ← pack_ink]
  change (pack K).symm _ * _ = _
  rw [LinearEquiv.symm_apply_apply, map_mul, mul_assoc, mul_smul_comm, ← map_mul,
    diagonal_adjugate, map_nsmul, map_one, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat,
    inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0), mul_one]

theorem mark_injective : Function.Injective mark := by
  intro M N e
  apply ink_injective ℚ
  rw [← unmark_mark, ← unmark_mark, e]

/-! ## Integral lattice -/

theorem mark_two (x : Fin 4 → ℤ) : ∃ M, mark M = (2 : ℕ) • x := by
  refine ⟨(pack ℤ).symm x * diagonal.adj.mat, ?_⟩
  rw [mark_apply, mul_assoc, adjugate_diagonal, mul_smul_comm, mul_one, map_nsmul,
    LinearEquiv.apply_symm_apply]

theorem lift_res (N : ℕ) {x y : Fin 4 → ℤ} (e : res N x = res N y) :
    ∃ z, y = x + N • z := by
  have d (i) : (N : ℤ) ∣ y i - x i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun e.symm i
  choose z hz using d
  refine ⟨z, ?_⟩
  funext i
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← hz, add_sub_cancel]

theorem lift_mark (L : ℕ) (M : Mat ℤ) (y : Fin 4 → ℤ)
    (e : res (2*L) (mark M) = res (2*L) y) :
    ∃ N, mark N = y ∧ ink (ZMod L) M = ink (ZMod L) N := by
  obtain ⟨z, rfl⟩ := lift_res (2*L) e
  obtain ⟨C, hC⟩ := mark_two z
  refine ⟨M + L • C, ?_, ?_⟩
  · rw [map_add, map_nsmul, hC, mul_comm 2, mul_smul]
  · rw [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod L), ZMod.natCast_self, zero_smul, add_zero]

/-! ## Tiles and signs -/

theorem mark_det (A : Box) {n} (h : mark A.mat ∈ tiles n) :
    2 * A.det = n := by
  rw [mark_box] at h
  have e := det_of_tile h
  rw [Box.det_mat, map_mul, diagonal_det, mul_comm A.det] at e
  exact Int.ofNat_inj.mp e

theorem box_of_mark {M : Mat ℤ} {n} (h : mark M ∈ tiles n) :
    ∃ A : Box, A.mat = M := by
  rw [mark_apply] at h
  have e := det_of_tile h
  rw [Matrix.det_mul, Box.det_mat, diagonal_det] at e
  obtain ⟨i,j,k⟩ := mem_tiles.mp h
  exact ⟨⟨M, by omega⟩, rfl⟩

theorem link_mark (A : Box) :
    link (A.q • o₋) (A.q • o₁) o₀ ∞ =
      if mark A.mat ∈ tiles (2 * A.det) then Classic.sign (mark A.mat) else 0 := by
  rw [mark_box, show 2 * A.det = (A * diagonal).det by simp [mul_comm],
    ← diagonal_zero, ← diagonal_infty, ← mul_smul, ← mul_smul, ← map_mul]
  split
  · exact link_sign ‹_›
  · exact not_ne_iff.mp ((link_tile _).not.mpr ‹_›)

end OAI.NumberTheory.RankCircuits.XL.Cross
