module

public import OAI.NumberTheory.Langlands.LatticeModifications.Warp.Lens
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Inverse function theorem and density normalization
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Warp

open Set Filter Topology

variable {d : ℕ} {w : Box d → Box d}

private lemma extend (h : ContDiffAt ℝ 2 w 0) :
    ∃ f, Continuous f ∧ f =ᶠ[𝓝 0] w := by
  obtain ⟨r,p,e⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (h.eventually (by decide))
  let c (x : Box d) := (r / max r ‖x‖) • x
  have m (x : Box d) : 0 < max r ‖x‖ := p.trans_le (le_max_left ..)
  have t : Continuous c :=
    (continuous_const.div (continuous_const.max continuous_norm)
      (fun x => (m x).ne')).smul continuous_id
  refine ⟨w ∘ c, continuous_iff_continuousAt.mpr fun x => ?_, ?_⟩
  · have l : c x ∈ Metric.closedBall 0 r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      unfold c
      rw [norm_smul, Real.norm_of_nonneg (div_pos p (m x)).le, div_mul_eq_mul_div]
      exact (div_le_iff₀ (m x)).mpr (mul_le_mul_of_nonneg_left (le_max_right ..) p.le)
    exact (e l).continuousAt.comp (t.continuousAt)
  · filter_upwards [Metric.closedBall_mem_nhds (0 : Box d) p] with x hx
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    simp [c,max_eq_left hx,p.ne']

lemma Arrow.invert (a : Arrow d) : ∃ p : Lens d, p.back = a := by
  have h := a.smooth.hasStrictFDerivAt' a.deriv (by decide)
  let w := h.localInverse a.f a.L 0
  have s : ContDiffAt ℝ 2 w 0 := by
    have t := a.smooth.to_localInverse a.deriv (by decide)
    rw [a.zero] at t
    exact t
  have j := h.to_localInverse.hasFDerivAt
  have r := h.eventually_right_inverse
  have q := h.localInverse_apply_image
  rw [a.zero] at j r q
  obtain ⟨f,c,e⟩ := extend s
  have hd : |LinearMap.det a.L.symm.toLinearMap| = 1 := by
    change |LinearMap.det a.L.toLinearEquiv.symm.toLinearMap| = 1
    rw [LinearEquiv.det_coe_symm, abs_inv]
    exact (congrArg Inv.inv a.det).trans inv_one
  let b : Arrow d := ⟨f,e.eq_of_nhds.trans q, s.congr_of_eventuallyEq e,
    a.L.symm, j.congr_of_eventuallyEq e, hd⟩
  refine ⟨⟨b,a,c,?_,?_⟩,rfl⟩
  · filter_upwards [e,r] with x u v using (congrArg a.f u).trans v
  · filter_upwards [a.lim.eventually e,h.eventually_left_inverse] with x u v using u.trans v

lemma focus (hd : 0 < d) (z : w 0 = 0) (h : ContDiffAt ℝ 2 w 0)
    (i : Function.Injective (fderiv ℝ w 0)) :
    ∃ p : Lens d, ∃ c : ℝ, 0 < c ∧
      c ^ d = |LinearMap.det (fderiv ℝ w 0).toLinearMap| ∧
      ∀ x, p.back.f (c • x) = w x := by
  let D := fderiv ℝ w 0
  let J := LinearMap.det D.toLinearMap
  have hp : 0 < |J| := by
    let E := LinearEquiv.ofInjectiveEndo D.toLinearMap i
    change 0 < |LinearMap.det E.toLinearMap|
    rw [← LinearEquiv.coe_det]
    exact abs_pos.mpr (Units.ne_zero _)
  let c := |J| ^ ((d : ℝ)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos hp _
  have he : c ^ d = |J| := Real.rpow_inv_natCast_pow hp.le hd.ne'
  let T := c⁻¹ • ContinuousLinearMap.id ℝ (Box d)
  have hT : Function.Injective T := smul_right_injective _ (inv_ne_zero hc.ne')
  let L := (LinearEquiv.ofInjectiveEndo (D.comp T).toLinearMap
    (i.comp hT)).toContinuousLinearEquiv
  have dh : HasFDerivAt (w ∘ T) (D.comp T) 0 := by
    apply HasFDerivAt.comp _ _ T.hasFDerivAt
    rw [map_zero]
    exact (h.differentiableAt (by decide)).hasFDerivAt
  have s : ContDiffAt ℝ 2 (w ∘ T) 0 :=
    ContDiffAt.comp 0 (by simpa) T.contDiff.contDiffAt
  have det : |LinearMap.det L.toLinearMap| = 1 := by
    have e : L.toLinearMap = c⁻¹ • D.toLinearMap :=
      LinearMap.ext fun x => D.map_smul c⁻¹ x
    have f : Module.finrank ℝ (Box d) = d := by simp [Box]
    rw [e,LinearMap.det_smul, f, abs_mul, abs_pow, abs_inv, abs_of_pos hc, inv_pow, he]
    exact inv_mul_cancel₀ hp.ne'
  let a : Arrow d := ⟨w ∘ T,by simpa, s,L,dh,det⟩
  obtain ⟨p,b⟩ := a.invert
  refine ⟨p,c,hc,he,fun x => ?_⟩
  rw [b]
  exact congrArg w (inv_smul_smul₀ hc.ne' x)

variable {H : Type} {C : CubeChart H d} {q : Box d → H} {c : ℝ}

lemma scaled_cube (hc : 0 < c)
    (h : ∀ᶠ x in 𝓝 0, C.atPt (c • x) = q x) :
    ∀ᶠ ℓ in 𝓝 0, C.cube (c * ℓ) = q '' {x | ‖x‖ ≤ ℓ/2} := by
  obtain ⟨r,p,e⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [gt_mem_nhds p] with ℓ hℓ
  have eq (x) (hx : ‖x‖ ≤ ℓ/2) : C.atPt (c • x) = q x :=
    e (by rw [dist_zero_right]; linarith)
  have g (x : Box d) : ‖c • x‖ ≤ c * ℓ/2 ↔ ‖x‖ ≤ ℓ/2 := by
    rw [norm_smul,Real.norm_of_nonneg hc.le,mul_div_assoc,mul_le_mul_iff_right₀ hc]
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    let x := c⁻¹ • y
    have ex : c • x = y := smul_inv_smul₀ hc.ne' _
    have k := (g x).mp (by rwa [ex])
    exact ⟨x,k,(eq x k).symm.trans (congrArg _ ex)⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,(g x).mpr hx,eq x hx⟩

open MeasureTheory

lemma scaled_density [Group H] [TopologicalSpace H] [MeasurableSpace H]
    {ν : Measure H} (k : C.OK ν) (hc : 0 < c)
    (h : ∀ᶠ x in 𝓝 0, C.atPt (c • x) = q x) :
    Tendsto (fun ℓ => ν.real (q '' {x | ‖x‖ ≤ ℓ/2}) / ℓ ^ d)
      (𝓝[>] 0) (𝓝 (C.c * c ^ d)) := by
  have u : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t : Tendsto (fun ℓ => c * ℓ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using u.const_mul c,
       (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ => mul_pos hc⟩
  refine ((k.calibrated.comp t).mul_const (c^d)).congr' ?_
  filter_upwards [(scaled_cube hc h).filter_mono nhdsWithin_le_nhds] with ℓ e
  rw [Function.comp_apply,e,mul_pow,div_mul_eq_div_div_swap,
    div_mul_cancel₀ _ (pow_pos hc d).ne']

end OAI.NumberTheory.Langlands.LatticeModifications.Warp
