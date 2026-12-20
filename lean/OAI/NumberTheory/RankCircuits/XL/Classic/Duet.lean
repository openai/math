module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Tile
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Torch

/-! Tile weights via products of two Lambert series. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Analytic Quasi

namespace Duet

abbrev X := Fin 4 → ℤ
abbrev R (N : ℕ) := Fin 4 → ZMod N
variable {N : ℕ}

def render : (X → ℂ) →ₗ[ℂ] PowerSeries ℂ where
  toFun f := PowerSeries.mk fun n => ∑ x ∈ tiles n, sign x * f x
  map_add' f g := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem coeff_render (f : X → ℂ) (n : ℕ) :
    (render f).coeff n = ∑ x ∈ tiles n, sign x * f x := by simp [render]

def pairs (n : ℕ) : Finset (ℤ × ℤ) :=
  let s := Finset.Icc (-(n:ℤ)) n
  (s ×ˢ s).filter fun a => 0 < n ∧ a.1 * a.2 = n

theorem mem_pairs {n} {a : ℤ × ℤ} : a ∈ pairs n ↔ 0 < n ∧ a.1 * a.2 = n := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ← abs_le]
  refine and_iff_right_of_imp ?_
  rintro ⟨hn,he⟩
  have aux (x : ℤ) (hd : x ∣ a.1*a.2) : |x| ≤ n := by
    rw [he] at hd
    exact Int.le_of_dvd (by omega) (by rcases abs_choice x with h|h <;> simp [h,hd])
  exact ⟨aux _ (dvd_mul_right ..), aux _ (dvd_mul_left ..)⟩

def join (a b : ℤ × ℤ) : X := ![a.1, a.2, b.1, b.2]

open Finset in
theorem tiles_sum (f : X → ℂ) (n : ℕ) :
    ∑ x ∈ tiles n, f x =
      ∑ m ∈ antidiagonal n, ∑ a ∈ pairs m.1, ∑ b ∈ pairs m.2, f (join a b) := by
  let index (x : X) := ((x 0 * x 1).toNat, (x 2 * x 3).toNat)
  have hi : ∀ x ∈ tiles n, index x ∈ antidiagonal n := by
    simp only [mem_tiles, index, mem_antidiagonal]
    omega
  rw [← sum_fiberwise_of_maps_to hi]
  refine sum_congr rfl ?_
  rintro ⟨k,l⟩ hk
  rw [← sum_product']
  refine sum_nbij' (fun x => ((x 0,x 1),(x 2,x 3))) (fun a => join a.1 a.2) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_filter, mem_tiles, index, Prod.mk.injEq, mem_product, mem_pairs]; omega
  · rw [mem_antidiagonal] at hk
    simp [mem_pairs, mem_tiles, index, join]
    omega
  · intro x _
    funext i; fin_cases i <;> rfl
  · intros; rfl
  · intro x _
    congr 1
    funext i; fin_cases i <;> rfl

theorem torch_pairs (r s : ZMod N) (i j n : ℕ) :
    (torch N r s i j).coeff n =
      ∑ a ∈ pairs n, if (a.1 : ZMod N) = r ∧ (a.2 : ZMod N) = s
        then (Int.sign a.1 : ℂ) * (a.1:ℂ)^i * (a.2:ℂ)^j else 0 := by
  rw [coeff_torch, finsum_eq_sum_of_support_subset _ (s := pairs n)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨hp,he⟩ := mem_pairs.mp ha
    simp only [torchTerm, hp, he, true_and]
  · intro a ha
    change torchTerm .. ≠ 0 at ha
    rw [torchTerm] at ha
    split at ha
    · next h => exact mem_pairs.mpr ⟨h.1, h.2.1⟩
    · contradiction

abbrev Index := Fin 4 →₀ ℕ

def cell (r : R N) (e : Index) (x : X) : ℂ :=
  if res N x = r then ∏ i, (x i : ℂ) ^ e i else 0

theorem render_cell (r : R N) (e : Index) :
    render (cell r e) =
      torch N (r 0) (r 1) (e 0) (e 1) * torch N (r 2) (r 3) (e 2) (e 3) := by
  ext n
  rw [coeff_render, tiles_sum, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [torch_pairs, torch_pairs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hx : res N (join a b) = r ↔
      ((a.1 : ZMod N) = r 0 ∧ (a.2 : ZMod N) = r 1) ∧
      (b.1 : ZMod N) = r 2 ∧ (b.2 : ZMod N) = r 3 := by
    simp [funext_iff, Fin.forall_fin_succ, res, join, and_assoc]
  rw [cell, ite_mul, zero_mul, mul_ite, mul_ite, mul_zero, mul_zero, ← ite_and]
  simp only [hx]
  split
  · simp [sign, Fin.prod_univ_four, join]
    ring
  · rfl

variable [NeZero N] [Lantern]

theorem cell_qm {r : R N} (h : ∀ i, r i ≠ 0) (e : Index) :
    render (cell r e) ∈ qm (N^2) (Finsupp.degree e + 2) := by
  rw [render_cell, Finsupp.degree_eq_sum, Fin.sum_univ_four, show
    e 0 + e 1 + e 2 + e 3 + 2 = (e 0 + e 1 + 1) + (e 2 + e 3 + 1) by omega]
  exact qm_mul (torch_qm (h _) (h _) _ _) (torch_qm (h _) (h _) _ _)

theorem cell_hol {r : R N} (h : ∀ i, r i ≠ 0) :
    render (cell r 0) ∈ hol (N^2) 2 := by
  rw [render_cell]
  exact hol_mul (torch_hol (h 0) (h 1) 0) (torch_hol (h 2) (h 3) 0)

/-- Locally constant tile weights. -/
theorem render_hol (f : X → ℂ) (cut : ∀ x, ¬(∀ i, res N x i ≠ 0) → f x = 0)
    (period : ∀ x y, res N x = res N y → f x = f y) :
    render f ∈ hol (N^2) 2 := by
  let lift (r : R N) : X := fun i => (r i).val
  have hr (r : R N) : res N (lift r) = r := by ext; simp [res, lift]
  have he : f = ∑ r : R N, f (lift r) • cell r 0 := by
    ext x
    simp [cell]
    exact period _ _ (hr _).symm
  rw [he, map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  by_cases h : ∀ i, r i ≠ 0
  · rw [map_smul]; exact Submodule.smul_mem _ _ (cell_hol h)
  · rw [cut _ (by simpa only [hr] using h), zero_smul, map_zero]; exact Submodule.zero_mem _

end Duet
end OAI.NumberTheory.RankCircuits.XL.Classic
