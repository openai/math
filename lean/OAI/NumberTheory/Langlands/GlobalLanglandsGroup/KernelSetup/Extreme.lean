module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup.Kernel
public import Mathlib.Analysis.Convex.Extreme

/-!
# Extreme kernels have irreducible cyclic models

This is analogous to the irreducibility criterion for a pure state.
There may be many designated generating vectors, and when cutting by
a reducing projection we normalize by their **total squared norm**.
-/

open scoped InnerProductSpace
open Submodule

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup

variable {A V ι : Type} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    [AddCommGroup V] [Module ℂ V] {S : KernelSetup A V ι}
    {B : ℝ} {K : V → V → ℂ}

private lemma scale {r : ℝ} (hr : 0 ≤ r) (h : S.IsKernel B K) :
    S.IsKernel (r * B) (r • K) where
  conj_symm x y := by simp [h.conj_symm]
  re_nonneg x := by simpa using mul_nonneg hr (h.re_nonneg x)
  add_left x y z := by simp [h.add_left]
  smul_left x y c := by simp [h.smul_left, mul_left_comm]
  adj a x y := by simp [h.adj]
  le a x := by
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (h.le a x) hr
  bound t := by
    simpa [Finset.mul_sum] using mul_le_mul_of_nonneg_left (h.bound t) hr

private lemma extreme_add_scaled {K₁ K₂ : V → V → ℂ} {B₁ B₂ : ℝ}
    (h₁ : S.IsKernel B₁ K₁) (h₂ : S.IsKernel B₂ K₂)
    (he : K₁ + K₂ ∈ (S.kernels (B₁ + B₂)).extremePoints ℝ)
    (p₁ : 0 < B₁) (p₂ : 0 < B₂) :
    ((B₁ + B₂) / B₁) • K₁ = K₁ + K₂ := by
  have hb := add_pos p₁ p₂
  refine (mem_extremePoints_iff_left.mp he).2 _ ?hk (((B₁ + B₂) / B₂) • K₂) ?_ ?_
  case hk => simpa [kernels, p₁.ne'] using scale (div_nonneg hb.le p₁.le) h₁
  · simpa [kernels, p₂.ne'] using scale (div_nonneg hb.le p₂.le) h₂
  · refine ⟨_, _, div_pos p₁ hb, div_pos p₂ hb, ?_, ?_⟩
    · rw [← add_div, div_self hb.ne']
    · rw [smul_smul, smul_smul, div_mul_div_cancel₀ hb.ne', div_mul_div_cancel₀ hb.ne',
        div_self p₁.ne', div_self p₂.ne', one_smul, one_smul]

private lemma split_charge {f g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ t : Finset ι, ∑ i ∈ t, f i + ∑ i ∈ t, g i ≤ B) :
    ∃ C, (∀ t : Finset ι, ∑ i ∈ t, f i ≤ C) ∧ (∀ t : Finset ι, ∑ i ∈ t, g i ≤ B - C) := by
  classical
  have ub (t s : Finset ι) : ∑ i ∈ t, f i ≤ B - ∑ i ∈ s, g i :=
    le_sub_iff_add_le.mpr ((add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => hf i))
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun i _ _ => hg i))).trans
        (h (t ∪ s)))
  have hb : BddAbove (Set.range fun t : Finset ι => ∑ i ∈ t, f i) := by
    refine ⟨B - ∑ i ∈ (∅ : Finset ι), g i, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ub t ∅
  exact ⟨_, fun t => le_ciSup hb t, fun s =>
    le_sub_comm.mpr (ciSup_le (fun t => ub t s))⟩

namespace Model

variable (M : S.Model)

private lemma stable_orth (U : Submodule ℂ M.H) (st : ∀ a, ∀ x ∈ U, M.rep a x ∈ U)
    (a : A) (x : M.H) (hx : x ∈ Uᗮ) : M.rep a x ∈ Uᗮ := by
  intro y hy
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact hx _ (by simpa only [map_star, ContinuousLinearMap.star_eq_adjoint] using st (star a) y hy)

private noncomputable def cut (U : Submodule ℂ M.H) [U.HasOrthogonalProjection]
    (st : ∀ a, ∀ x ∈ U, M.rep a x ∈ U) : S.Model :=
  { M with
    asVec := U.starProjection.toLinearMap ∘ₗ M.asVec
    rep_asVec := by
      intro a x
      change M.rep a (U.starProjection _) = U.starProjection _
      rw [← M.rep_asVec]
      symm
      apply eq_starProjection_of_mem_orthogonal
      · exact st _ _ (starProjection_apply_mem ..)
      · rw [← map_sub]
        exact M.stable_orth U st _ _ (sub_starProjection_mem_orthogonal _) }

private lemma cut_kernel (U : Submodule ℂ M.H) [U.HasOrthogonalProjection]
    (st : ∀ a, ∀ x ∈ U, M.rep a x ∈ U) (x y : V) :
    (M.cut U st).kernel x y = ⟪M.asVec x, U.starProjection (M.asVec y)⟫_ℂ := by
  change ⟪U.starProjection _, U.starProjection _⟫_ℂ = _
  rw [inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (starProjection_apply_mem ..)]

private lemma cut_pos (U : Submodule ℂ M.H) [U.HasOrthogonalProjection]
    (st : ∀ a, ∀ x ∈ U, M.rep a x ∈ U)
    (hd : DenseRange M.asVec) (hu : U ≠ ⊥)
    (hb : S.IsKernel B (M.cut U st).kernel) : 0 < B := by
  by_contra! hn
  have hzero (x : V) : (M.cut U st).asVec x = 0 := by
    induction x using S.induction_on with
    | gen a i =>
      have hi := S.gen_bound _ _ hb i
      rw [Real.sqrt_eq_zero_of_nonpos hn, norm_le_zero_iff] at hi
      rw [← rep_asVec, hi, map_zero]
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x hx => rw [map_smul, hx, smul_zero]
  have h (z : M.H) : U.starProjection z = 0 :=
    hd.induction_on z (isClosed_eq (by fun_prop) continuous_const) hzero
  exact hu (eq_bot_iff.mpr (fun z hz => (starProjection_eq_self_iff.mpr hz).symm.trans (h z)))

/-- A cyclic model of an extreme kernel is irreducible (or zero). -/
theorem irreducible_of_extreme (hd : DenseRange M.asVec)
    (he : M.kernel ∈ (S.kernels B).extremePoints ℝ)
    (U : Submodule ℂ M.H) (hc : IsClosed (U : Set M.H))
    (st : ∀ a, ∀ x ∈ U, M.rep a x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  let : CompleteSpace U := hc.isComplete.completeSpace_coe
  by_contra! hnontriv
  let L := M.cut U st
  let R := M.cut Uᗮ (M.stable_orth U st)
  have hLR : L.kernel + R.kernel = M.kernel := by
    ext x y : 2
    dsimp only [L, R, Pi.add_apply]
    rw [M.cut_kernel, M.cut_kernel, ← inner_add_right, starProjection_orthogonal_val,
      add_sub_cancel]
    rfl
  have hb (t : Finset ι) :
      ∑ i ∈ t, ‖L.asVec (S.gen i)‖ ^ 2 + ∑ i ∈ t, ‖R.asVec (S.gen i)‖ ^ 2 ≤ B := by
    have hk : S.IsKernel B (L.kernel + R.kernel) := hLR ▸ he.1
    simpa only [Pi.add_apply, Complex.add_re, kernel_re, Finset.sum_add_distrib] using hk.bound t
  obtain ⟨C, hC, hD⟩ := split_charge (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hb
  have hp := M.cut_pos U st hd hnontriv.1 (L.isKernel hC)
  have hp' := M.cut_pos Uᗮ _ hd (mt orthogonal_eq_bot_iff.mp hnontriv.2) (R.isKernel hD)
  obtain hf := extreme_add_scaled (L.isKernel hC) (R.isKernel hD)
    (by rwa [hLR, add_sub_cancel]) hp hp'
  rw [add_sub_cancel, hLR] at hf
  -- Contradiction on a vector orthogonal to U.
  have eqn (z : M.H) : (B / C) • ⟪z, U.starProjection z⟫_ℂ = ⟪z, z⟫_ℂ := by
    induction z using hd.induction_on
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    rename_i x
    rw [← M.cut_kernel U st]
    exact congrFun (congrFun hf x) x
  refine hnontriv.2 (orthogonal_eq_bot_iff.mp (eq_bot_iff.mpr ?_))
  intro z hz
  have := eqn z
  rw [(starProjection_apply_eq_zero_iff _).mpr hz, inner_zero_right, smul_zero] at this
  exact inner_self_eq_zero.mp this.symm

end Model

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup
