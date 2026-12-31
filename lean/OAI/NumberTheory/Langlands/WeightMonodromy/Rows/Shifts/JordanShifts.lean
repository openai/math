module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Shifts.RowsShifts
public import OAI.ArithmeticGeometry.Langlands.Word.Red
import OAI.ArithmeticGeometry.Langlands.Minpoly

/-!
# Integral shifts and their replies in word spaces

Main ingredients:
* shifted-row reply homomorphism
* recurrence via aeval modulo words
* many translations isolating one reply via cyclic - row duals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Shifts

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands
open Word Polynomial

variable {G K ι : Type} [Group G] [Fintype ι]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

structure Good (R : Shifts G K ι) : Prop where
  row (h) : ‖R.row h‖ ≤ 1
  right (h v) : ‖R.right h v‖ = ‖v‖
  act (v) : ‖R.act v‖ ≤ ‖v‖

variable (R : Shifts G K ι)

abbrev mu : K[X] := minpoly K R.act

def reply (n : ℕ) (h : G) (j : ℕ) : (ι → Word K n) →+ Word K n where
  toFun x := redVec n (R.row (R.g ^ j * h)) ⬝ᵥ x
  map_zero' := dotProduct_zero _
  map_add' _ _ := dotProduct_add ..

variable {R} {n : ℕ}

namespace Good

variable (hr : R.Good)
include hr

omit [LocalFld K] in
theorem coeff (i) : ‖R.mu.coeff i‖ ≤ 1 :=
  norm_coeff_minpoly_le_one R.act hr.act i

theorem red_aeval {p : K[X]} (hp : ∀ j, ‖p.coeff j‖ ≤ 1) (h : G) :
    RedVec (aeval R.act p (R.row h)) (∑ j ∈ Finset.range (p.natDegree + 1),
      red n (p.coeff j) • redVec n (R.row (R.g ^ j * h))) := by
  rw [aeval_row]
  intro i
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Red.sum fun j _ ↦ (red_self (hp j)).mul (redVec_self (hr.row _) i)

theorem eval_reply {p : K[X]} (hp : ∀ j, ‖p.coeff j‖ ≤ 1)
    (h : G) (x : ι → Word K n) :
    redVec n (aeval R.act p (R.row h)) ⬝ᵥ x =
      ∑ j ∈ Finset.range (p.natDegree + 1), red n (p.coeff j) * R.reply _ h j x := by
  rw [(hr.red_aeval hp h).eq, sum_dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ smul_dotProduct ..

theorem recurrence (h : G) (x : ι → Word K n) :
    ∑ j ∈ Finset.range (R.mu.natDegree + 1), red n (R.mu.coeff j) * R.reply _ h j x = 0 := by
  rw [← hr.eval_reply hr.coeff, minpoly.aeval, LinearMap.zero_apply, RedVec.zero.eq,
    zero_dotProduct]

end Good

local notation "ℓ" => (resChar K : ℕ)

def track (n s : ℕ) (v : ι → K) (a : Word K (n - s)) : ι → Word K n :=
  redVec n ((ℓ : K)^s • (out a : K) • v)

theorem red_track {s : ℕ} {v : ι → K} (hv : ‖v‖ ≤ (ℓ : ℝ)^s)
    (a : Word K (n - s)) :
    RedVec ((ℓ : K)^s • (out a : K) • v) (track n s v a) := by
  apply redVec_self
  rw [norm_smul, norm_smul, norm_pow, norm_resChar, inv_pow]
  have : 0 < (ℓ : ℝ) := by exact_mod_cast (resChar K).property.pos
  rw [inv_mul_le_iff₀ (pow_pos this s), mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (out a).property).trans hv

theorem track_zero {s : ℕ} {v r : ι → K} (hv : ‖v‖ ≤ (ℓ : ℝ)^s)
    (hr : ‖r‖ ≤ 1) (z : r ⬝ᵥ v = 0) (a : Word K (n - s)) :
    redVec n r ⬝ᵥ track n s v a = 0 := by
  rw [← ((redVec_self hr).dot (red_track hv a)).eq, dotProduct_smul,
    dotProduct_smul, z, smul_zero, smul_zero, red_zero]

theorem track_inj {s : ℕ} (le : s ≤ n) {v r : ι → K} (hv : ‖v‖ ≤ (ℓ : ℝ)^s)
    (hr : ‖r‖ ≤ 1) (one : r ⬝ᵥ v = 1) :
    Function.Injective (fun a ↦ redVec n r ⬝ᵥ track n s v a) := by
  have lpos : 0 < (ℓ : ℝ) := by exact_mod_cast (resChar K).property.pos
  have val (a : Word K (n - s)) :
      Red ((ℓ : K)^s * (out a : K)) (redVec n r ⬝ᵥ track n s v a) := by
    simpa only [dotProduct_smul, one, smul_eq_mul, mul_one] using
      (redVec_self hr).dot (red_track hv a)
  intro a b e
  have h := ((val a).eq_iff (val b)).mp e
  rw [← mul_sub, norm_mul, norm_pow, norm_resChar, inv_pow,
    inv_mul_le_iff₀ (pow_pos lpos s)] at h
  apply ((red_out a).eq_iff (red_out b)).mpr
  rwa [pow_sub₀ _ lpos.ne' le, mul_inv_rev, inv_inv]

theorem Good.directions (hr : R.Good) :
    ∃ s : ℕ, ∀ n ≥ s, ∀ h, ∀ k < R.mu.natDegree, ∃ t : Word K (n - s) → ι → Word K n,
      Function.Injective (R.reply n h k ∘ t) ∧
      ∀ j < R.mu.natDegree, j ≠ k → ∀ a, R.reply n h j (t a) = 0 := by
  obtain ⟨C, hc⟩ := R.bounded_dual_shift (fun _ _ ↦ (hr.right ..).le)
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt C
    (show 1 < (ℓ : ℝ) from by exact_mod_cast (resChar K).property.one_lt)
  refine ⟨s, fun n le h k hk ↦ ?_⟩
  obtain ⟨v, hv, eq⟩ := hc h ⟨k, hk⟩
  replace hv := hv.trans hs.le
  refine ⟨track n s v, track_inj le hv (hr.row _) ?_, fun j hj ne ↦
    track_zero hv (hr.row _) ?_⟩
  · simpa using eq ⟨k, hk⟩
  · simpa [ne] using eq ⟨j, hj⟩

omit [LocalFld K] [IsUltrametricDist K] in
theorem Good.eval_norm (hr : R.Good) (p : K[X]) (h k : G) :
    ‖aeval R.act p (R.row h)‖ = ‖aeval R.act p (R.row k)‖ := by
  rw [← hr.right (h⁻¹*k) (aeval R.act p (R.row h)), right_aeval, mul_inv_cancel_left]

theorem Good.poly_track (hr : R.Good) (p : K[X]) (hp : aeval R.act p ≠ 0)
    (bd : ∀ h, ‖aeval R.act p (R.row h)‖ ≤ 1) :
    ∃ s : ℕ, ∀ n ≥ s, ∀ h, ∃ t : Word K (n - s) → ι → Word K n,
      Function.Injective (fun a ↦ redVec n (aeval R.act p (R.row h)) ⬝ᵥ t a) := by
  let y := aeval R.act p (R.row 1)
  obtain ⟨i, hy⟩ : ∃ i, y i ≠ 0 := by
    by_contra! eq
    exact R.aeval_ne hp 1 (funext eq)
  let v := (y i)⁻¹ • Pi.basisFun K ι i
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ‖v‖
    (show 1 < (ℓ : ℝ) from by exact_mod_cast (resChar K).property.one_lt)
  refine ⟨s, fun n le h ↦ ⟨track n s (dotAdj (R.right h⁻¹) v), track_inj le
    ((norm_dotAdj_le _ (fun _ ↦ (hr.right ..).le) _).trans hs.le) (bd h) ?_⟩⟩
  rw [dot_dotAdj, right_aeval, mul_inv_cancel]
  change y ⬝ᵥ ((y i)⁻¹ • Pi.basisFun K ι i) = 1
  rw [dotProduct_smul, dotProduct_comm, basisFun_dot, smul_eq_mul, inv_mul_cancel₀ hy]

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Shifts
