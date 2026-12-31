module

public import Mathlib.Data.Fintype.Perm
public import OAI.NumberTheory.Langlands.NFlag.Close
public import OAI.NumberTheory.Langlands.NFlag.Cube
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Correlation with independent bits

Given a flag and independent cuts, we majorize the excess in the slice
trace by a correlation with the cell outcome in a grading of the binary
cube. We average over grading orders for symmetry. The result is zero
for a free position and Lipschitz in ℓ² by Bessel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag.Cube

open Finset
open scoped BigOperators

/-- Elementary Bessel estimate, by testing against the linear part. -/
private theorem bessel {I K : Type*} [Fintype I] [Fintype K]
    {w : K → ℝ} (hw : ∀ k, 0 ≤ w k)
    {x : I → K → ℝ} (hx : ∀ i k, |x i k| ≤ 1)
    (orth : ∀ i j, i ≠ j → ∑ k, w k * (x i k * x j k) = 0)
    {f : K → ℝ} {D : ℝ} (hf : ∀ k, |f k| ≤ D * w k) :
    ∑ i, (∑ k, f k * x i k)^2 ≤ (D * ∑ k, w k)^2 := by
  classical
  let c i := ∑ k, f k * x i k
  let g k := ∑ i, c i * x i k
  have lin (q : K → ℝ) :
      ∑ k, q k * g k = ∑ i, c i * ∑ k, q k * x i k := by
    simp_rw [g, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  have energy : ∑ k, w k * g k^2 ≤ (∑ i, c i^2) * ∑ k, w k := by
    simp_rw [sq, ← mul_assoc]
    rw [lin, sum_mul]
    refine sum_le_sum fun i _ => ?_
    simp_rw [mul_right_comm (w _) (g _), lin, mul_assoc (w _)]
    rw [sum_eq_single i (fun j _ hj => by rw [orth i j (Ne.symm hj), mul_zero]) (by simp),
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_self_nonneg _)
    refine sum_le_sum fun k _ => mul_le_of_le_one_right (hw k) ?_
    rw [← sq, sq_le_one_iff_abs_le_one]; exact hx _ _
  have aux : (∑ k, f k * g k)^2 ≤ (∑ k, D^2 * w k) * ∑ k, w k * g k^2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun k _ => mul_nonneg (sq_nonneg _) (hw k)
    · exact fun k _ => mul_nonneg (hw k) (sq_nonneg _)
    · intro k _
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr ((hf k).trans (le_abs_self _))) (sq_nonneg _)).trans_eq (by ring)
  rw [lin, ← mul_sum] at aux
  change (∑ i, c i * c i)^2 ≤ _ at aux
  simp_rw [← sq] at aux
  let s := ∑ i, c i^2
  rcases le_or_gt s 0 with h | h
  · exact h.trans (sq_nonneg _)
  apply le_of_mul_le_mul_left _ h
  rw [← show s = ∑ i, (∑ k, f k * x i k)^2 from rfl, ← sq]
  exact ((aux.trans (mul_le_mul_of_nonneg_left energy
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => hw _))))).trans_eq (by unfold s; ring)

variable {I : Type*} [Fintype I]
    {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
    {n : ℕ} (v : I → L) (p : ℝ) (F : NFlag n L)

def score (k : Cells I) : ℝ :=
  F.slice (cut v (k.val+1)) - F.slice (cut v k.val)

theorem score_eq (k) : score v F k = ∑ j ∈ range n, share v (F.ge (j+1)) k := by
  simp [score, slice, share, inf_comm]

def corr (i : I) : ℝ := ∑ k, score v F k * (bit i k - p)

theorem corr_eq (i) :
    corr v p F i =
      ∑ j ∈ range n, ∑ k, share v (F.ge (j+1)) k * (bit i k - p) := by
  simp_rw [corr, score_eq, sum_mul]
  rw [sum_comm]

variable {v p F}

theorem Axis.corr_lower {i} (T : Axis v p i) (F : NFlag n L) :
    F.slice (v i) - p * F.tr ≤ corr v p F i := by
  rw [slice, tr, mul_sum, ← sum_sub_distrib, corr_eq]
  refine sum_le_sum fun j _ => ?_
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, sum_share, mul_comm p, inf_comm]
  exact sub_le_sub (T.lower _) le_rfl

theorem Axis.corr_zero {i} (T : Axis v p i)
    (h : ∀ j, T.has (F.ge j)) :
    corr v p F i = 0 := by
  rw [corr_eq]
  exact sum_eq_zero fun _ _ => T.mean_zero (h _)

theorem corr_change (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (T : ∀ i, Axis v p i) {G : NFlag n L} {d : ℕ} (h : Close F G d) :
    ∑ i, (corr v p F i - corr v p G i)^2 ≤ (d * mass (⊤ : L))^2 := by
  classical
  simp_rw [corr, ← sum_sub_distrib, ← sub_mul]
  rw [← sum_share v]
  apply bessel (share_nonneg v ⊤) _ (fun i j => (T i).orthogonal (T j))
  · intro k
    have hk : cut v k.val ≤ cut v (k.val+1) := by rw [cut_step]; exact le_sup_right
    have a := slice_inc_le F G hk d h.1
    have b := slice_inc_le G F hk d h.2
    rw [share, inf_top_eq, inf_top_eq, score, score, abs_le]
    constructor <;> linarith only [a,b]
  · intro i k
    rw [bit_eq, abs_le]
    split <;> constructor <;> linarith

theorem corr_map (e : L ≃o L) (he : ∀ x, mass (e x) = mass x)
    {G : NFlag n L} (h : ∀ i, G.ge i = e (F.ge i))
    (v : I → L) (p : ℝ) (i : I) :
    corr (e ∘ v) p G i = corr v p F i := by
  simp_rw [corr, score, ← map_cut, slice, h, ← map_inf, he]

variable [DecidableEq I]

def profile (v : I → L) (p : ℝ) (F : NFlag n L) (i : I) : ℝ :=
  𝔼 τ : Equiv.Perm I, corr (v ∘ τ) p F (τ.symm i)

def Axis.perm {i} (T : Axis v p i) (τ : Equiv.Perm I) :
    Axis (v ∘ τ) p (τ.symm i) where
  has := T.has
  top := T.top
  bot := T.bot
  inf := T.inf
  sup := T.sup
  measure hz := by simpa using T.measure hz
  other := fun _ hj => T.other _ (mt τ.eq_symm_apply.mpr hj)


theorem Axis.profile_lower {i} (T : Axis v p i) (F : NFlag n L) :
    F.slice (v i) - p * F.tr ≤ profile v p F i :=
  le_expect univ_nonempty fun τ _ => by simpa using (T.perm τ).corr_lower F

theorem Axis.profile_zero {i} (T : Axis v p i) (h : ∀ j, T.has (F.ge j)) :
    profile v p F i = 0 :=
  expect_eq_zero fun τ _ => (T.perm τ).corr_zero h

theorem profile_change (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (T : ∀ i, Axis v p i) {G : NFlag n L} {d : ℕ} (h : Close F G d) :
    ∑ i, (profile v p F i - profile v p G i)^2 ≤ (d * mass (⊤ : L))^2 := by
  simp_rw [profile, ← expect_sub_distrib]
  have jen (f : Equiv.Perm I → ℝ) : (𝔼 τ, f τ)^2 ≤ 𝔼 τ, f τ ^ 2 := by
    simpa using expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)
  refine le_trans (sum_le_sum fun _ _ => jen _) ?_
  rw [← expect_sum_comm]
  refine expect_le univ_nonempty fun τ _ => ?_
  rw [← Equiv.sum_comp τ]
  simp_rw [Equiv.symm_apply_apply]
  apply corr_change p0 p1 _ h
  exact fun i => by simpa using (T (τ i)).perm τ


theorem profile_action (e : L ≃o L) (he : ∀ x, mass (e x) = mass x)
    (π : Equiv.Perm I) (heπ : ∀ i, e (v i) = v (π i))
    {G : NFlag n L} (h : ∀ i, G.ge i = e (F.ge i)) (p : ℝ) (i) :
    profile v p G (π i) = profile v p F i := by
  symm
  apply Fintype.expect_equiv (Equiv.mulLeft π)
  intro τ
  change _ = corr (v ∘ (π * τ)) p G (τ.symm (π.symm (π i)))
  rw [← corr_map e he h, Equiv.symm_apply_apply,
    show e ∘ v ∘ τ = v ∘ (π * τ) from funext fun j => heπ _]

end OAI.NumberTheory.Langlands.NFlag.Cube

