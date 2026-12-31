module

public import OAI.Probability.Langlands.Cov.ResponseAPI
public import OAI.Probability.Langlands.Cov.Hot
public import OAI.Probability.Langlands.Cov.LDL
public import OAI.Probability.Langlands.Cov.Order

/-!
# Compression through a dummy

Suppose the cost extended with auxiliary blocks satisfies a temperature
bound for heating graph rows. Any chosen subspace of the corresponding
main rows inherits the bound at the main input.

We send the auxiliary scale to zero on directions contributing to the
chosen subspace, to infinity on complementary directions. The resulting
heating operation is close to split in whitened coordinates. For simplicity
we perturb the input near split to make the whitened operation exactly split.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix Topology
open Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "mat" => Matrix ι ι ℂ
local notation "auxm" => Matrix κ κ ℂ
local notation "both" => Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ

private theorem get_frame {p j : auxm} (hpj : p + j = 1)
    (hp : p*p = p) (hj : j*j = j) (h₁ : p*j = 0) (h₂ : j*p = 0)
    {r : ℝ} (hr : r ≠ 0) :
    ∃ D : Frame κ, (D : auxm) = r • p + r⁻¹ • j := by
  refine ⟨⟨_, r⁻¹ • p + r • j, ?_, ?_⟩, rfl⟩ <;>
    simp [mul_add, add_mul, hp, hj, h₁, h₂, smul_smul, hr, hpj]

private theorem perturb (C : Matrix κ ι ℂ) (F : Frame ι) (H : Herm ι)
    (hh : H.val * H.val = H.val)
    (hw : ∃ B : Matrix ι κ ℂ, B * (C * (F : mat)) = H.val) :
    ∃ (J : Herm κ) (W : ℝ → Frame (ι ⊕ κ)),
      H.tr + J.tr = Fintype.card κ ∧ Continuous W ∧ W 0 = 1 ∧
      ∀ r ≠ 0, ∃ D : Frame κ,
        RowProj (Matrix.fromCols C 1 * ((F.prod D * W r : Frame _) : both)) (H.prod J) := by
  let M := C * (F : mat)
  have : ∃ B : Matrix ι κ ℂ, B * M = H.val ∧ H.val * B = B := by
    obtain ⟨B,hB⟩ := hw
    exact ⟨H.val * B, by rw [Matrix.mul_assoc, hB, hh], by rw [← Matrix.mul_assoc, hh]⟩
  obtain ⟨B,hBM,hHB⟩ := this
  let p := (proj B).val
  have hp : p * p = p := (rowProj_proj B).idempotent
  have hBp : B * p = B := (rowProj_proj B).1
  have hpm : p * M * B = p := by
    obtain ⟨L,hL⟩ := (rowProj_proj B).2
    change p = _ at hL
    rw [hL, Matrix.mul_assoc L, hBM, Matrix.mul_assoc, hHB]
  let J := 1 - proj B
  let j := J.val
  have je : j = 1 - p := rfl
  refine ⟨J, fun r ↦ lower (-r • (j * M)) * upper (-r • B), ?_, ?_, ?_, ?_⟩
  · have ht : H.val.trace = p.trace := by
      conv_rhs => rw [← hpm, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hBp, hBM]
    rw [Herm.tr, Herm.tr, show J.val = 1 - p from je, ht, Matrix.trace_sub, Complex.sub_re, add_sub_cancel]
    simp
  · fun_prop
  · simp
  intro r hr
  have hpj : p * j = 0 := by rw [je, mul_sub, hp, mul_one, sub_self]
  have hjp : j * p = 0 := by rw [je, sub_mul, hp, one_mul, sub_self]
  have hj : j * j = j := by nth_rw 1 [je]; rw [sub_mul, hpj, sub_zero, one_mul]
  have hpj' : p + j = 1 := by rw [je, add_sub_cancel]
  obtain ⟨D,hD⟩ := get_frame hpj' hp hj hpj hjp hr
  refine ⟨D, ?_⟩
  simp only [Units.val_mul, ← Matrix.mul_assoc, Frame.coe_prod, coe_lower, coe_upper,
    Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero,
    zero_add]
  have eq₁ : C * (F : mat) + (D : auxm) * (-r • (j * M)) = p * M := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hD, add_mul, Matrix.smul_mul, Matrix.smul_mul,
      hpj, smul_zero, zero_add, hj, Matrix.smul_mul, neg_smul, smul_inv_smul₀ hr]
    change M - j * M = _
    rw [je, Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
  rw [eq₁, Matrix.mul_smul, hpm, hD, neg_smul, neg_add_cancel_left]
  have hBj : B * j = 0 := by rw [je, Matrix.mul_sub, Matrix.mul_one, hBp, sub_self]
  let X := Matrix.fromCols (p * M) (r⁻¹ • j)
  let V := Matrix.fromRows B (r • j)
  have hv : V * X = (H.prod J).val := by
    unfold V X
    rw [Matrix.fromRows_mul_fromCols, ← Matrix.mul_assoc, hBp, hBM,
      Matrix.mul_smul, hBj, smul_zero, Matrix.smul_mul, ← Matrix.mul_assoc, hjp,
      Matrix.zero_mul, smul_zero, Matrix.smul_mul, Matrix.mul_smul, hj, smul_inv_smul₀ hr]
    rfl
  have hx : X * V = 1 := by
    unfold X V
    rw [Matrix.fromCols_mul_fromRows, hpm, Matrix.smul_mul, Matrix.mul_smul, hj,
      inv_smul_smul₀ hr, hpj']
  change RowProj X _
  exact ⟨by rw [← hv, ← Matrix.mul_assoc, hx, Matrix.one_mul], V, hv.symm⟩

variable {f : Point ι → ℝ} {t : ℝ} {g : Point (ι ⊕ κ) → ℝ}

theorem ray_prod (F : Frame ι) (D : Frame κ) (H : Herm ι) (J : Herm κ) (s : ℝ) :
    ray (F.prod D) (H.prod J) s = (ray F H s).prod (ray D J s) := by
  simp [ray, Herm.smul_prod]

theorem ray_neg (F : Frame ι) (H : Herm ι) (s : ℝ) :
    ray F (-H) s = ray F H (-s) := by simp [ray]

theorem one_prod_one : (1 : Point ι).prod (1 : Point κ) = 1 := Point.ext Matrix.fromBlocks_one

private theorem ray_approx {L} (hg : Lip L g) (R W : Frame (ι ⊕ κ)) (H) (s) :
    g (ray R H s) - g (R • (1 : Point (ι ⊕ κ))) ≤
    g (ray (R*W) H s) - g ((R*W) • (1 : Point (ι ⊕ κ))) +
      (L * dist (W • exp (s • H)) (exp (s • H)) +
        L * dist (W • (1 : Point (ι ⊕ κ))) 1) := by
  simp only [ray, mul_smul]
  have h := fun Q ↦ abs_le.mp (hg (R • (W • Q)) (R • Q))
  simp only [dist_smul] at h
  linarith [(h (exp (s • H))).2, (h 1).1]

theorem Dummy.compress_hot (hg : Dummy f t g) {C : Matrix κ ι ℂ}
    (ht : HotBound g t (Matrix.fromCols C 1))
    (F : Frame ι) (H : Herm ι)
    (hh : H.val * H.val = H.val)
    (hw : ∃ B : Matrix ι κ ℂ, B * (C * (F : mat)) = H.val)
    {s : ℝ} (hs : 0 ≤ s) :
    f (ray F (-H) s) - f (F • (1 : Point ι)) ≤ -t * s * H.tr := by
  obtain ⟨J,W,htr,hc,h0,hW⟩ := perturb C F H hh hw
  obtain ⟨L,hL⟩ := hg.lip
  let A := exp (s • -H.prod J)
  let err := fun r ↦ L * dist (W r • A) A + L * dist (W r • (1 : Point (ι ⊕ κ))) 1
  have te : Tendsto err (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous err := by unfold err; fun_prop
    simpa [err,h0] using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [ray_neg, ← add_zero (-t * s * H.tr)]
  apply ge_of_tendsto (te.const_add _)
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨D,hD⟩ := hW r hr
  have h := (ray_approx hL (F.prod D) (W r) (-H.prod J) s).trans
    (add_le_add_left (ht _ _ hD s hs) (err r))
  rw [ray_neg, ray_prod, ← one_prod_one, prod_smul_prod, hg.split, hg.split, logVol_ray,
    ← htr] at h
  linarith only [h]

theorem Dummy.dual (hg : Dummy f t g) : Dummy (fun P ↦ f P⁻¹) (-t) (fun Q ↦ g Q⁻¹) where
  lip := by
    obtain ⟨L,h⟩ := hg.lip
    exact ⟨L, fun P Q ↦ by simpa using h P⁻¹ Q⁻¹⟩
  split P Q := by rw [inv_prod, hg.split, logVol_inv, mul_neg, neg_mul]

omit [DecidableEq κ] in
theorem ColdBound.dual {C : Matrix ι κ ℂ} (h : ColdBound f t C) :
    HotBound (fun P ↦ f P⁻¹) (-t) Cᴴ := by
  intro F H hr s hs
  beta_reduce
  rw [inv_ray, inv_smul_point, inv_one_point, neg_neg, neg_neg]
  apply h _ _ _ _ hs
  rw [Matrix.conjTranspose_mul, ← coe_dual, dual_dual]
  exact hr

theorem ColdBound.dual_graph {C : Matrix ι κ ℂ}
    (h : ColdBound g t (Matrix.fromRows C 1)) :
    HotBound (fun Q ↦ g Q⁻¹) (-t) (Matrix.fromCols Cᴴ 1) := by
  simpa only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_one] using h.dual

theorem Dummy.compress_cold (hg : Dummy f t g) {C : Matrix ι κ ℂ}
    (ht : ColdBound g t (Matrix.fromRows C 1))
    (F : Frame ι) (H : Herm ι)
    (hh : H.val * H.val = H.val)
    (hw : ∃ B : Matrix ι κ ℂ, B * ((F : mat)⁻¹ * C)ᴴ = H.val)
    {s : ℝ} (hs : 0 ≤ s) :
    f (ray F H s) - f (F • (1 : Point ι)) ≤ t * s * H.tr := by
  simp only [Matrix.conjTranspose_mul, ← coe_dual] at hw
  simpa only [neg_neg, inv_ray, inv_smul_point, inv_one_point, dual_dual] using
    hg.dual.compress_hot ht.dual_graph (Cov.dual F) H hh hw hs

end OAI.Probability.Langlands.Cov

namespace OAI.Probability.Langlands.Cov

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Monotonicity -/

private theorem monotone_aux {f : (ι → ℝ) → ℝ}
    (h : ∀ (y : ι → ℝ) i (s : ℝ), 0 ≤ s → f (y - s • Pi.single i 1) ≤ f y) :
    Monotone f := by
  intro x y hxy
  have e : x = y - ∑ i, (y i - x i) • Pi.single i 1 := by
    ext i
    simp [Pi.single_apply]
  rw [e]
  generalize (Finset.univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, add_comm, ← sub_sub]
    exact (h _ _ _ (sub_nonneg.mpr (hxy i))).trans ih

variable {f : Point ι → ℝ}

theorem monotone_of_proj
    (h : ∀ (F : Frame ι) (H : Herm ι), H.val * H.val = H.val → ∀ s : ℝ, 0 ≤ s →
      f (ray F H (-s)) ≤ f (F • (1 : Point ι))) :
    Monotone f := by
  have aux (F : Frame ι) : Monotone (fun x ↦ f (F • diag x)) := by
    apply monotone_aux
    intro y i s hs
    let H := Herm.diag (Pi.single i 1)
    have hh : H.val * H.val = H.val := by
      unfold H
      rw [Herm.val_diag, Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      by_cases j = i <;> simp [*]
    have e := h (F * (diag y).frame) H hh s hs
    unfold H at e
    rw [ray, Herm.smul_diag, exp_diag, mul_smul, frame_diag_smul, neg_smul, ← sub_eq_add_neg,
      mul_smul, Point.frame_smul_one] at e
    exact e
  intro P Q hpq
  obtain ⟨F,x,y,rfl,rfl⟩ := simultaneous_diag P Q
  rw [smul_le_smul_iff, diag_le_diag] at hpq
  exact aux F hpq

local notation "mat" => Matrix ι ι ℂ

variable {t : ℝ} {g : Point (ι ⊕ ι) → ℝ}

theorem Dummy.order_hot (hg : Dummy f t g)
    (ht : HotBound (κ := ι) g t (Matrix.fromCols 1 1)) {P Q} (h : P ≤ Q) :
    t * (logVol Q - logVol P) ≤ f Q - f P := by
  have hm : Monotone (fun P ↦ f P - t * logVol P) := by
    apply monotone_of_proj
    intro F H hh s hs
    have hc := hg.compress_hot ht F H hh
      ⟨H.val * ((F⁻¹ : Frame ι) : mat), by rw [one_mul, mul_assoc, Units.inv_mul, mul_one]⟩ hs
    rw [ray_neg] at hc
    rw [logVol_ray]
    linarith only [hc]
  linarith only [show f P - t * logVol P ≤ _ from hm h]

theorem Dummy.order_cold (hg : Dummy f t g)
    (ht : ColdBound (κ := ι) g t (Matrix.fromRows 1 1)) {P Q} (h : P ≤ Q) :
    f Q - f P ≤ t * (logVol Q - logVol P) := by
  have hc := hg.dual.order_hot
    (by simpa only [Matrix.conjTranspose_one] using ht.dual_graph)
    (inv_le_inv_iff.mpr h)
  simp only [inv_inv, logVol_inv] at hc
  linarith only [hc]

end OAI.Probability.Langlands.Cov
