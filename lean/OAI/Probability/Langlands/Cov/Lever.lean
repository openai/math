module

public import OAI.Probability.Langlands.Cov.Monotone

/-!
# Lever inequality

By heating/cooling bounds and dummy splitting:
* the cold dummy at temperature zero just sees the marginal;
* the other dummy sees the independent-block value even after the
  auxiliary block is added to the main block.

Since their difference is Lipschitz with a precise constant this yields a
strong estimate for variation under addition of (variable) auxiliary noise.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix Topology
open Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

local notation "mat" => Matrix ι ι ℂ
local notation "auxm" => Matrix κ κ ℂ

theorem ColdBound.bound {g : Point ι → ℝ} {d} {B : Matrix ι κ ℂ} (h : ColdBound g d B)
    (Q : Point ι) {s : ℝ} (hs : 0 ≤ s) :
    g (cold Q B s) - g Q ≤ d * s * Fintype.card κ := by
  rw [← Q.frame_smul_one, cold_frame]
  exact h _ _ (rowProj_proj _) s hs

theorem HotBound.bound {g : Point ι → ℝ} {d} {A : Matrix κ ι ℂ} (h : HotBound g d A)
    (Q : Point ι) {s : ℝ} (hs : 0 ≤ s) :
    g (hot Q A s) - g Q ≤ -d * s * Fintype.card κ := by
  rw [← Q.frame_smul_one, hot_frame]
  exact h _ _ (rowProj_proj _) s hs

variable [DecidableEq κ]

theorem cold_prod_right (P : Point ι) (Q : Point κ) (s : ℝ) :
    cold (P.prod Q) (Matrix.fromRows 0 (1 : auxm)) s = P.prod (scale s Q) := by
  have hr : (Matrix.fromRows (0 : Matrix ι κ ℂ) (1 : auxm)).rank = Fintype.card κ := by
    apply le_antisymm (Matrix.rank_le_card_width _)
    simpa [Matrix.fromCols_mul_fromRows, Matrix.rank_one] using
      Matrix.rank_mul_le_right (Matrix.fromCols 0 (1 : auxm))
        (Matrix.fromRows (0 : Matrix ι κ ℂ) (1 : auxm))
  apply Point.ext
  rw [cold_formula _ _ hr, ← Point.val_inv, inv_prod]
  simp only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Point.val_prod,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows,
    Matrix.zero_mul, Matrix.mul_zero, zero_add,
    one_mul, mul_one]
  rw [← Point.val_inv, inv_inv, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  simp [sub_smul]

theorem hot_prod_right (P : Point ι) (Q : Point κ) (s : ℝ) :
    hot (P.prod Q) (Matrix.fromCols 0 (1 : auxm)) s = P.prod (scale (-s) Q) := by
  apply inv_injective
  simp [inv_hot, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    cold_prod_right, inv_scale]

theorem cold_lower_right (P : Point ι) (Q : Point κ) (C : Matrix κ ι ℂ) (s : ℝ) :
    cold (lower C • P.prod Q) (Matrix.fromRows 0 (1 : auxm)) s =
      lower C • P.prod (scale s Q) := by
  rw [cold_smul, ← Matrix.GeneralLinearGroup.coe_inv, inv_lower]
  simp [Matrix.fromBlocks_mul_fromRows, cold_prod_right]

theorem hot_upper_right (P : Point ι) (Q : Point κ) (C : Matrix ι κ ℂ) (s : ℝ) :
    hot (upper C • P.prod Q) (Matrix.fromCols 0 (1 : auxm)) s =
      upper C • P.prod (scale (-s) Q) := by
  rw [hot_smul]
  simp [Matrix.fromCols_mul_fromBlocks, hot_prod_right]

theorem cold_upper_graph (P : Point ι) (Q : Point κ) (C : Matrix ι κ ℂ) (s : ℝ) :
    cold (upper C • P.prod Q) (Matrix.fromRows C (1 : auxm)) s =
      upper C • P.prod (scale s Q) := by
  rw [cold_smul, ← Matrix.GeneralLinearGroup.coe_inv, inv_upper]
  simp [Matrix.fromBlocks_mul_fromRows, cold_prod_right]

variable {f : Point ι → ℝ} {d : ℝ}

section Dummy

variable {g : Point (ι ⊕ κ) → ℝ}

private theorem dummy_slope (hg : Dummy f d g)
    (P : Point ι) (Q : Point κ) (U : Frame (ι ⊕ κ)) (l : Filter ℝ) [l.NeBot]
    (hs : ∀ᶠ s in l, g (U • P.prod (scale s Q)) - g (U • P.prod Q) =
      d * s * Fintype.card κ)
    (ht : Tendsto (fun s ↦ dist (U • P.prod (scale s Q)) (P.prod (scale s Q))) l (𝓝 0)) :
    g (U • P.prod Q) = f P + d * logVol Q := by
  obtain ⟨L,hL⟩ := hg.lip
  have hd : |f P + d * logVol Q - g (U • P.prod Q)| ≤ L * 0 := by
    apply ge_of_tendsto (ht.const_mul L)
    filter_upwards [hs] with s hs
    refine le_trans ?_ (hL _ _)
    apply le_of_eq
    congr 1
    rw [hg.split, logVol_scale]
    linarith only [hs]
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at hd
  exact hd.symm

theorem Dummy.marginal (hg : Dummy f 0 g) (hm : Monotone g)
    (hc : ColdBound g 0 (Matrix.fromRows 0 (1 : auxm))) (Q : Point (ι ⊕ κ)) :
    g Q = f Q.fst := by
  obtain ⟨C,P,R,rfl⟩ := exists_lower_prod Q
  rw [fst_lower, Point.fst_prod, dummy_slope hg P R _ atTop _ (tendsto_lower_prod_scale C P R)]
  · simp
  filter_upwards [eventually_ge_atTop 0] with s hs
  apply le_antisymm
  · simpa only [cold_lower_right] using hc.bound (lower C • P.prod R) hs
  · rw [zero_mul, zero_mul, sub_nonneg]
    exact hm (smul_mono _ ((prod_le_prod_iff ..).mpr ⟨le_rfl,
      by simpa using scale_mono_left (P := R) hs⟩))

theorem Dummy.upper (hg : Dummy f d g) {C : Matrix ι κ ℂ}
    (hh : HotBound g d (Matrix.fromCols 0 (1 : auxm)))
    (hc : ColdBound g d (Matrix.fromRows C (1 : auxm)))
    (P : Point ι) (Q : Point κ) :
    g (Cov.upper C • P.prod Q) = f P + d * logVol Q := by
  apply dummy_slope hg P Q _ atBot _ (tendsto_upper_prod_scale C P Q)
  filter_upwards [eventually_le_atBot 0] with s hs
  have h₁ := hh.bound (Cov.upper C • P.prod Q) (neg_nonneg.mpr hs)
  have h₂ := hc.bound (Cov.upper C • P.prod (scale s Q)) (neg_nonneg.mpr hs)
  rw [hot_upper_right, neg_neg] at h₁
  rw [cold_upper_graph, scale_neg_scale] at h₂
  linarith only [h₁,h₂]

theorem Dummy.lip_left (hg : Dummy f d g) : ∃ L, Lip L f := by
  obtain ⟨L,h⟩ := hg.lip
  use L
  intro P Q
  let R : Point κ := 1
  have hv : dist (P.prod R) (Q.prod R) = dist P Q := by
    apply (sq_eq_sq₀ (Point.dist_nonneg ..) (Point.dist_nonneg ..)).mp
    simp
  simpa only [hg.split, add_sub_add_right_eq_sub, hv] using h (P.prod R) (Q.prod R)

end Dummy

open scoped ComplexOrder

omit [Fintype ι] [DecidableEq ι] in
/-- Addition of covariance matrices. -/
def Point.plus (P Q : Point ι) : Point ι := ⟨_, P.posDef.add Q.posDef⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem Point.val_plus (P Q : Point ι) : (P.plus Q).val = P.val + Q.val := rfl

theorem smul_plus (F : Frame ι) (P Q : Point ι) :
    F • P.plus Q = (F • P).plus (F • Q) :=
  Point.ext (by simp [mul_add, add_mul])

theorem fst_upper_one (P Q : Point ι) :
    (upper (1 : mat) • P.prod Q).fst = P.plus Q :=
  Point.ext (by simp [Point.val_fst, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply])

theorem HasLever.lip (hf : HasLever f d) : ∃ L, Lip L f := by
  obtain ⟨_,_,_,_,hg,_⟩ := hf
  exact hg.lip_left

theorem HasLever.lever_sq (hf : HasLever f d) (P Q R : Point ι) (s : ℝ) :
    (f (P.plus (scale s R)) - f (Q.plus R) - (f P - f Q) - d * s * Fintype.card ι)^2 ≤
      d^2 * Fintype.card ι * (dist Q P^2 + s^2 * Fintype.card ι) := by
  obtain ⟨_,_,g,h,hg,hh,hL,_,hc,h₁,h₂,u,hu,hhw⟩ := hf
  have hm : Monotone g := by
    intro X Y h
    simpa only [zero_mul, sub_nonneg] using hu.order_hot hhw h
  let U := upper (1 : mat)
  have hl := hL (U • Q.prod R) (U • P.prod (scale s R))
  simp only [Pi.sub_apply, hg.marginal hm hc, U, hh.upper h₁ h₂, fst_upper_one,
    logVol_scale, dist_smul] at hl
  have e := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), dist_prod_sq,
    dist_scale_sq, Point.dist_self, sub_self, mul_zero, add_zero, zero_pow (by decide),
    zero_add] at e
  apply le_trans _ e
  apply le_of_eq
  congr 1
  ring

end OAI.Probability.Langlands.Cov
