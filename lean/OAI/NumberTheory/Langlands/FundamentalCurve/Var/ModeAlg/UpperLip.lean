module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Compression

/-!
# Lipschitz control by comparison at all strict uppers

Elementary analytic step of hidden-state covariance proof.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Topology Filter

variable {M : ModeAlg} {ι : Type} [Fintype ι]

namespace ModeAlg

theorem le_zero_of_upper
    {g : M.Sq ι → ℝ} (hg : LocallyLipschitzOn {x | x.IsHermitian} g)
    {X : M.Sq ι} (hX : X.IsHermitian)
    {r : ℝ} (h : ∀ Z, M.PD (Z-X) → r ≤ g X - g Z) : r ≤ 0 := by
  have ht : Tendsto (fun t : ℝ => t • M.eye ι + X) (𝓝[>] 0) (𝓝[{x | x.IsHermitian}] X) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (ht.smul (tendsto_const_nhds (x := M.eye ι))).add (tendsto_const_nhds (x := X))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (M.pd_eye.smul ht).hermitian.add hX
  rw [← sub_self (g X)]
  apply ge_of_tendsto (tendsto_const_nhds.sub ((hg.continuousOn X hX).tendsto.comp ht))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h _ (by rw [add_sub_cancel_right]; exact M.pd_eye.smul ht)

private theorem upper_ball (M : ModeAlg) (ι : Type) [Fintype ι] :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ X Y : M.Sq ι, X.IsHermitian → Y.IsHermitian → X ≠ Y →
        ∃ Z : M.Sq ι,
          M.PD (Z-X) ∧ M.PD (Z-Y) ∧ dist X Z ≤ k * dist X Y := by
  obtain ⟨C, hC, h⟩ := M.exists_pd_bound (ι := ι)
  refine ⟨C * ‖M.eye ι‖, by positivity, fun X Y hX hY hxy =>
    ⟨(C * dist X Y) • M.eye ι + X, ?_, ?_, ?_⟩⟩
  · rw [add_sub_cancel_right]
    exact M.pd_eye.smul (mul_pos hC (dist_pos.mpr hxy))
  · rw [add_sub_assoc, dist_eq_norm]
    exact h _ (hX.sub hY) (sub_ne_zero.mpr hxy)
  · rw [dist_comm X (_+X), dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hC.le dist_nonneg)]
    exact le_of_eq (by ring)

theorem lip_of_upper
    {s : Set (M.Sq ι)} (hs : ∀ X ∈ s, X.IsHermitian)
    {f g : M.Sq ι → ℝ} (hg : LocallyLipschitzOn {x | x.IsHermitian} g)
    (h : ∀ X ∈ s, ∀ Y ∈ s, ∀ Z, M.PD (Z-X) → M.PD (Z-Y) → f X - f Y ≤ g X - g Z) :
    LocallyLipschitzOn s f := by
  obtain ⟨k, hk, up⟩ := upper_ball M ι
  intro W hW
  obtain ⟨K, t, ht, hlip⟩ := @hg W (hs _ hW)
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhdsWithin_iff.mp ht
  let d := r / (1 + 2*k)
  have hd : 0 < d := by unfold d; positivity
  have he : d * (1 + 2*k) = r := div_mul_cancel₀ _ (by positivity)
  let t' := Metric.ball W d ∩ s
  have h' : ∀ {X}, X ∈ t' → ∀ {Y}, Y ∈ t' → f X - f Y ≤ K * k * dist X Y := by
    rintro X ⟨bx, hX⟩ Y ⟨by', hY⟩
    rw [Metric.mem_ball] at bx by'
    by_cases e : X = Y
    · simp [e]
    obtain ⟨Z, hx, hy, hz⟩ := up X Y (hs _ hX) (hs _ hY) e
    have symm : Z.IsHermitian := by
      simpa using hx.hermitian.add (hs _ hX)
    have dxy : dist X Y ≤ d+d :=
      (dist_triangle_right X Y W).trans (add_le_add bx.le by'.le)
    have xt : X ∈ t := sub ⟨Metric.mem_ball.mpr (by nlinarith), hs _ hX⟩
    have zt : Z ∈ t := by
      refine sub ⟨Metric.mem_ball.mpr ?_, symm⟩
      apply lt_of_le_of_lt (dist_triangle Z X W)
      rw [dist_comm Z X]
      linarith [mul_le_mul_of_nonneg_left dxy hk]
    apply le_trans (h X hX Y hY Z hx hy)
    calc
      _ ≤ dist (g X) (g Z) := by rw [Real.dist_eq]; exact le_abs_self _
      _ ≤ K * dist X Z := hlip.dist_le_mul _ xt _ zt
      _ ≤ K * k * dist X Y := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hz K.coe_nonneg
  refine ⟨⟨K*k, mul_nonneg K.coe_nonneg hk⟩, t',
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hd)) self_mem_nhdsWithin, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro X hX Y hY
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨h' hX hY, by rw [dist_comm]; exact h' hY hX⟩

end ModeAlg
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

