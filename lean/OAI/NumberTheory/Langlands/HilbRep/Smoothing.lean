module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.HilbRepIntegral
public import OAI.NumberTheory.Langlands.HilbRep.Vector
public import Mathlib.MeasureTheory.Group.Measure
public import OAI.NumberTheory.Langlands.SmoothIntegral
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.LieTheory.Langlands.Bump
import OAI.LieTheory.Langlands.Conv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Smoothing and density of smooth vectors

Compactly supported smooth convolution sends the Hilbert space
continuously into the space of smooth vectors. As applications:

* Smooth vectors are dense.
* For a stable subspace of smooth vectors, its closure in the smooth
  topology coincides with the smooth vectors in its Hilbert closure.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory

namespace OAI.NumberTheory.Langlands.HilbRep

open LieTheory LieTheory.Langlands MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] (π : HilbRep G)

section Lift

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [ContinuousSMul ℂ E] [BarrelledSpace ℂ E]

lemma continuous_smooth_linearMap (L : E →ₗ[ℂ] π.Smooth)
    (hc : Continuous (fun x => (L x : π))) : Continuous L := by
  rw [π.smooth_continuous_iff]
  intro xs
  induction xs with
  | nil => exact hc
  | cons X xs ih =>
    let T : E →L[ℂ] π := ⟨(π.sVal.comp (π.dρs xs)).toLinearMap.comp L, ih⟩
    let D (t : ℝ) : E →L[ℂ] π :=
      t⁻¹ • ((π.ρ (LieAlg.exp (t • X))).comp T - T)
    have h : Tendsto (fun t x => D t x) (𝓝[≠] 0)
        (𝓝 (fun x => (π.dρs (X :: xs) (L x) : π))) :=
      tendsto_pi_nhds.mpr fun x =>
        (π.sVal.continuous.tendsto _).comp (π.tendsto_dρ X (π.dρs xs (L x)))
    exact (continuousLinearMapOfTendsto D h).continuous

lemma exists_smooth_lift (T : E →L[ℂ] π)
    (h : ∀ x, Langlands.Smooth (fun g => π.ρ g (T x))) :
    ∃ L : E →L[ℂ] π.Smooth, ∀ x, (L x : π) = T x := by
  let L : E →ₗ[ℂ] π.Smooth :=
    { toFun := fun x => ⟨T x, h x⟩
      map_add' := fun x y => Smooth.ext (map_add T x y)
      map_smul' := fun c x => Smooth.ext (map_smul T c x) }
  exact ⟨⟨L, π.continuous_smooth_linearMap L T.continuous⟩, fun _ => rfl⟩

end Lift

section Measure

variable [MeasurableSpace G]

/-- Smoothing operator (for smooth compactly supported `f` and left Haar `μ`). -/
def smoothing (μ : Measure G) (f : G → ℂ) : π →L[ℂ] π.Smooth :=
  Classical.epsilon fun T => ∀ v : π, (T v : π) = π.op μ f v

variable [BorelSpace G] (μ : Measure G) {f : G → ℂ}

variable [Measure.IsHaarMeasure μ]

omit [IsMatrixLie G] [Measure.IsHaarMeasure μ] in
lemma integrable_smul_ρ_compact [hμ : IsHaarMeasureForMapOrZero μ] (hf : Continuous f) (hs : HasCompactSupport f) (v : π) :
    Integrable (fun g => f g • π.ρ g v) μ := by
  let := hμ.haar
  exact (hf.smul (π.continuous_ρ v)).integrable_of_hasCompactSupport hs.smul_right

lemma ρ_op_compact (hf : Continuous f) (hs : HasCompactSupport f) (v : π) (g : G) :
    π.ρ g (π.op μ f v) = ∫ a, f (g⁻¹ * a) • π.ρ a v ∂μ := by
  rw [π.op_apply (π.integrable_smul_ρ_compact μ hf hs),
    ← (π.ρ g).integral_comp_comm (π.integrable_smul_ρ_compact μ hf hs v)]
  conv_rhs => rw [← integral_mul_left_eq_self _ g]
  simp only [map_smul, inv_mul_cancel_left, π.ρ_mul]

lemma smooth_op (hf : Langlands.Smooth f) (hs : HasCompactSupport f) (v : π) :
    Langlands.Smooth (fun g => π.ρ g (π.op μ f v)) := by
  let L (a : G) := (ContinuousLinearMap.toSpanSingleton ℂ (π.ρ a v)).restrictScalars ℝ
  have hL : Continuous L := continuous_clm_apply.mpr fun z =>
    continuous_const.smul (π.continuous_ρ v)
  have h := (dominatedLeftJets_conv (μ := μ) hf.comp_inv
    (hs.comp_homeomorph (Homeomorph.inv G)) hL.locallyIntegrable).isC_integral (by simp)
  simp only [mul_inv_rev, inv_inv] at h
  simp only [π.ρ_op_compact μ hf.continuous hs]
  exact h

lemma val_smoothing (hf : Langlands.Smooth f) (hs : HasCompactSupport f) (v : π) :
    (π.smoothing μ f v : π) = π.op μ f v :=
  Classical.epsilon_spec (π.exists_smooth_lift _ (π.smooth_op μ hf hs)) v

lemma sIntegrable_smul_sρ (hf : Continuous f) (hs : HasCompactSupport f) (v : π.Smooth) :
    π.SIntegrable μ (fun g => f g • π.sρ g v) :=
  π.sIntegrable_of_hasCompactSupport (hf.smul (π.continuous_sρ v)) hs.smul_right

lemma smoothing_eq_sIntegral (hf : Langlands.Smooth f) (hs : HasCompactSupport f) (v : π.Smooth) :
    π.smoothing μ f v = π.sIntegral μ (fun g => f g • π.sρ g v) := by
  apply Smooth.ext
  rw [π.val_smoothing μ hf hs, π.op_apply (π.integrable_smul_ρ_compact μ hf.continuous hs),
    π.val_sIntegral (π.sIntegrable_smul_sρ μ hf.continuous hs v)]
  rfl

lemma smoothing_mem {S : Submodule ℂ π.Smooth} (hc : IsClosed (S : Set π.Smooth))
    (hf : Langlands.Smooth f) (hs : HasCompactSupport f)
    {v : π.Smooth} (hv : ∀ g, π.sρ g v ∈ S) : π.smoothing μ f v ∈ S := by
  rw [π.smoothing_eq_sIntegral μ hf hs]
  exact π.sIntegral_mem (π.sIntegrable_smul_sρ μ hf.continuous hs v) hc
    (Eventually.of_forall fun g => S.smul_mem _ (hv g))

/-- Fundamental lemma with smooth bumps. -/
lemma eq_zero_of_smooth_test (F : G → ℂ) (hc : Continuous F)
    (h : ∀ f : G → ℂ, Langlands.Smooth f → HasCompactSupport f →
      ∫ g, f g * F g ∂μ = 0) (g : G) : F g = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, hb, hs, hsub, hn, hone⟩ :=
    exists_smooth_nonneg_integral_one μ ((hc.tendsto g) (Metric.ball_mem_nhds (F g) hε))
  let f (x) : ℂ := b x
  have hf : Langlands.Smooth f := hb.clm Complex.ofRealCLM
  have hs' : HasCompactSupport f := hs.comp_left Complex.ofReal_zero
  have hi := hb.continuous.integrable_of_hasCompactSupport (μ := μ) hs
  have hfF : Integrable (fun x => f x * F x) μ :=
    (hf.continuous.smul hc).integrable_of_hasCompactSupport hs'.smul_right
  calc
    ‖F g‖ = ‖∫ x, f x * F g - f x * F x ∂μ‖ := by
      rw [integral_sub _ hfF, h f hf hs', sub_zero, integral_mul_const]
      · simp only [f, integral_complex_ofReal, hone, Complex.ofReal_one, one_mul]
      · exact (hf.continuous.integrable_of_hasCompactSupport hs').mul_const _
    _ ≤ ∫ x, b x * ε ∂μ := by
      refine norm_integral_le_of_norm_le (hi.mul_const ε) (Eventually.of_forall fun x => ?_)
      dsimp only [f]
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn x)]
      by_cases hn' : b x = 0
      · simp [hn']
      · refine mul_le_mul_of_nonneg_left ?_ (hn x)
        have hx : dist (F x) (F g) < ε := hsub (subset_tsupport b hn')
        simpa only [← dist_eq_norm, dist_comm (F g)] using hx.le
    _ = 0 + ε := by rw [integral_mul_const, hone, one_mul, zero_add]

end Measure

lemma mem_closure_of_annihilator {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] (S : Submodule ℂ E) (x : E)
    (h : ∀ L : E →L[ℂ] ℂ, (∀ y ∈ S, L y = 0) → L x = 0) :
    x ∈ S.topologicalClosure := by
  by_contra hx
  obtain ⟨L, c, hL, hLx⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (S.topologicalClosure.restrictScalars ℝ).convex S.isClosed_topologicalClosure hx
  have he : L 0 = L x := by
    rw [map_zero, h L]
    intro y hy
    by_contra hn
    have hl := hL _ (S.le_topologicalClosure (S.smul_mem (L x / L y) hy))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hl
    exact lt_asymm hl hLx
  rw [← he] at hLx
  exact lt_asymm (hL 0 S.topologicalClosure.zero_mem) hLx

section Measure

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]

lemma mem_closure_of_smooth_op (S : Submodule ℂ π) (v : π)
    (h : ∀ f, Langlands.Smooth f → HasCompactSupport f → π.op μ f v ∈ S) :
    v ∈ S.topologicalClosure := by
  refine mem_closure_of_annihilator _ _ fun L hL => ?_
  rw [← π.ρ_one v]
  refine eq_zero_of_smooth_test μ (fun g => L (π.ρ g v)) (L.continuous.comp (π.continuous_ρ v))
    (fun f hf hs => ?_) 1
  have hi := π.integrable_smul_ρ_compact μ hf.continuous hs
  have he := hL _ (h f hf hs)
  rw [π.op_apply hi, ← L.integral_comp_comm (hi v)] at he
  simpa only [map_smul, smul_eq_mul] using he

lemma mem_closure_of_smoothing (S : Submodule ℂ π.Smooth) (v : π.Smooth)
    (h : ∀ f, Langlands.Smooth f → HasCompactSupport f → π.smoothing μ f v ∈ S) :
    v ∈ S.topologicalClosure := by
  refine mem_closure_of_annihilator _ _ fun L hL => ?_
  suffices L (π.sρ 1 v) = 0 by simpa only [map_one, one_apply_eq_self]
  refine eq_zero_of_smooth_test μ (fun g => L (π.sρ g v)) (L.continuous.comp (π.continuous_sρ v))
    (fun f hf hs => ?_) 1
  have he := hL _ (h f hf hs)
  rw [π.smoothing_eq_sIntegral μ hf hs v,
    π.map_sIntegral (π.sIntegrable_smul_sρ μ hf.continuous hs v)] at he
  simpa only [map_smul, smul_eq_mul] using he

end Measure

/-- Density of smooth vectors. -/
lemma denseRange_sVal : DenseRange π.sVal := by
  borelize G
  intro v
  exact π.mem_closure_of_smooth_op Measure.haar π.sVal.range v
    (fun _ hf hs => ⟨_, π.val_smoothing Measure.haar hf hs v⟩)

/-- A stable subspace of smooth vectors has smooth closure equal to
the smooth vectors in its Hilbert closure. -/
lemma mem_smooth_closure {S : Submodule ℂ π.Smooth}
    (hs : ∀ g v, v ∈ S → π.sρ g v ∈ S) {v : π.Smooth}
    (hv : (v : π) ∈ closure (π.sVal '' (S : Set π.Smooth))) :
    v ∈ closure (S : Set π.Smooth) := by
  borelize G
  suffices v ∈ S.topologicalClosure.topologicalClosure from
    S.isClosed_topologicalClosure.closure_subset this
  refine π.mem_closure_of_smoothing Measure.haar _ v (fun f hf hc => ?_)
  have h : IsClosed {x | π.smoothing Measure.haar f x ∈ S.topologicalClosure} :=
    S.isClosed_topologicalClosure.preimage (π.smoothing Measure.haar f).continuous
  refine closure_minimal ?_ h hv
  rintro _ ⟨x, hx, rfl⟩
  exact π.smoothing_mem Measure.haar S.isClosed_topologicalClosure hf hc (v := x)
    (fun g => S.le_topologicalClosure (hs g x hx))

lemma dense_smooth {S : Submodule ℂ π.Smooth}
    (hs : ∀ g v, v ∈ S → π.sρ g v ∈ S)
    (hd : Dense (π.sVal '' (S : Set π.Smooth))) :
    Dense (S : Set π.Smooth) :=
  fun v => π.mem_smooth_closure hs (hd v)

end OAI.NumberTheory.Langlands.HilbRep
