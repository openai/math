module

public import OAI.Yamabe.TorusCap.BoundaryFieldSliceData
public import OAI.Yamabe.Sobolev.HartleyDefs
public import OAI.Yamabe.Boundary.TorusFrequencies
import OAI.Yamabe.Sobolev.HartleyPartialDerivatives
import OAI.Yamabe.Sobolev.Hartley
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
Elementary calculus for the orthonormal frame derivatives on the torus.
-/

public section
noncomputable section

namespace Yamabe.TorusCap
open Manifolds Filter Topology Set

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Tor3 → E}

private theorem diff_twrap (f : Tor3 → E) (x : Fin 3 → ℝ) :
    Manifolds.diff f (torusQuotient x) = fderiv ℝ (f ∘ torusQuotient) x := by
  unfold Manifolds.diff diffWithin
  have h₁ : coord (torusQuotient x) (torusQuotient x) = 0 := by
    simp [coord_torus]
  have h₂ : leafTargetOn (torusQuotient x) univ = Metric.ball 0 (1 / 2 : ℝ) := by
    simpa [leafTargetOn, leafTarget] using leafTarget_torus (torusQuotient x)
  have h₃ : coord (f (torusQuotient x)) ∘ f ∘ inverseCoord (torusQuotient x) =
      fun t => (f ∘ torusQuotient) (t + x) := by
    ext t
    simp only [Function.comp_apply, inverseCoord_torus, torusQuotient_add]
    rfl
  rw [h₁, h₂, h₃, fderivWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by norm_num)),
    fderiv_comp_add_right, zero_add]

/--
Formula for the orthonormal-frame directional derivative via
the periodic lift to Euclidean space.
-/
theorem sliceDerivative_twrap (i : Fin 3) (f : Tor3 → E) (x : Fin 3 → ℝ) :
    sliceDerivative i f (torusQuotient x) = fderiv ℝ (f ∘ torusQuotient) x (Hexagonal.e i) := by
  rw [sliceDerivative, diff_twrap]

/-- Smoothness of the periodic lift. -/
theorem contDiff_lift_of_smooth (hf : Smooth 1 f) :
    ContDiff ℝ 1 (f ∘ torusQuotient) := by
  -- This proof directly uses the defining charts, minimizing imports.
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  let x₀ : Tor3 := torusQuotient x
  have hx : Space.Fits 1 f univ x₀ := by
    have H : ∀ᶠ z in 𝓝 x₀, Space.Fits 1 f univ z := by
      simpa using (hf x₀).test
    exact H.self_of_nhds
  obtain ⟨g, hpc, he⟩ := hx.chart 1 (by simp)
  have hs := hpc.self_of_nhds.1
  change ContDiffAt ℝ _ (g (Space.parameter x₀) : (Fin 3 → ℝ) → E) (torusLog (x₀ - x₀)) at hs
  rw [sub_self, torusLog_zero] at hs
  push_cast at hs
  have hs' : ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ => g (Space.parameter x₀) (z - x)) x :=
    ContDiffAt.comp x (f := fun z => z - x)
      (by simpa using hs) (by fun_prop)
  refine hs'.congr_of_eventuallyEq ?_
  rw [nhdsWithin_univ] at he
  have htx : Tendsto torusQuotient (𝓝 x) (𝓝 x₀) := continuous_torusQuotient.continuousAt
  filter_upwards [htx.eventually he, Metric.ball_mem_nhds x (show 0 < (1/2 : ℝ) by norm_num)]
    with z hz h
  change g (Space.parameter x₀) (torusLog (torusQuotient z - torusQuotient x)) = f (torusQuotient z) at hz
  rw [← torusQuotient_sub, torusLog_torusQuotient (by simpa [Metric.mem_ball, dist_eq_norm] using h)] at hz
  exact hz.symm

theorem continuous_of_continuous_lift {X : Type*} [TopologicalSpace X] {f : Tor3 → X}
     (hf : Continuous (f ∘ torusQuotient)) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have h : ContinuousAt (fun z => torusLog (z - y) + torusLog y) y :=
    ((continuousAt_torusLog (x := y - y) (by simp)).comp
      (f := fun z => z - y) (continuousAt_id.sub continuousAt_const)).add continuousAt_const
  simpa [Function.comp_def, torusQuotient_add] using hf.continuousAt.comp h

private theorem d_lift (hf : Smooth 1 f) (x) :
    DifferentiableAt ℝ (f ∘ torusQuotient) x :=
  (contDiff_lift_of_smooth hf).differentiable (by simp) x

theorem continuous_sliceDerivative (hf : Smooth 1 f) (i) : Continuous (sliceDerivative i f) := by
  refine continuous_of_continuous_lift ?_
  simp only [Function.comp_def, sliceDerivative_twrap]
  exact ((contDiff_lift_of_smooth hf).continuous_fderiv (by simp)).clm_apply continuous_const

theorem sliceDerivative_const (i) (c : E) (y) :
    sliceDerivative i (fun _ => c) y = 0 := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective y
  simp [sliceDerivative_twrap, Function.comp_def]

theorem sliceDerivative_zero (i) (y) : sliceDerivative i (0 : Tor3 → E) y = 0 :=
  sliceDerivative_const ..

variable {g : Tor3 → E}

theorem sliceDerivative_add (hf : Smooth 1 f) (hg : Smooth 1 g) (i) (y) :
    sliceDerivative i (f + g) y = sliceDerivative i f y + sliceDerivative i g y := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective y
  simp only [sliceDerivative_twrap]
  change fderiv ℝ ((f ∘ torusQuotient) + (g ∘ torusQuotient)) x _ = _
  rw [fderiv_add (d_lift hf x) (d_lift hg x)]
  rfl

theorem sliceDerivative_sub (hf : Smooth 1 f) (hg : Smooth 1 g) (i) (y) :
    sliceDerivative i (f - g) y = sliceDerivative i f y - sliceDerivative i g y := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective y
  simp only [sliceDerivative_twrap]
  change fderiv ℝ ((f ∘ torusQuotient) - (g ∘ torusQuotient)) x _ = _
  rw [fderiv_sub (d_lift hf x) (d_lift hg x)]
  rfl

theorem sliceDerivative_neg (i) (f : Tor3 → E) (y) : sliceDerivative i
    (-f) y = -sliceDerivative i f y := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective y
  simp only [sliceDerivative_twrap]
  change fderiv ℝ (-(f ∘ torusQuotient)) x _ = _
  rw [fderiv_neg]
  rfl

theorem sliceDerivative_smul (hf : Smooth 1 f) (i) (c : ℝ) (y) :
    sliceDerivative i (c • f) y = c • sliceDerivative i f y := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective y
  simp only [sliceDerivative_twrap]
  change fderiv ℝ (c • (f ∘ torusQuotient)) x _ = _
  rw [fderiv_const_smul (d_lift hf x)]
  rfl

theorem sliceDerivative_sum {κ : Type*} {s : Finset κ} {u : κ → Tor3 → E}
    (h : ∀ j ∈ s, Smooth 1 (u j)) (i) (y) :
    sliceDerivative i (∑ j ∈ s, u j) y = ∑ j ∈ s, sliceDerivative i (u j) y := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective y
  simp only [sliceDerivative_twrap]
  rw [show (∑ j ∈ s, u j) ∘ torusQuotient = ∑ j ∈ s, (u j ∘ torusQuotient)
        by ext; simp [Finset.sum_apply],
    fderiv_sum (fun j hj => d_lift (h j hj) x), sum_apply]

theorem sliceDerivative_clm (hf : Smooth 1 f) (L : E →L[ℝ] F) (i) (y) :
    sliceDerivative i (fun z => L (f z)) y = L (sliceDerivative i f y) := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective y
  simp only [sliceDerivative_twrap]
  change fderiv ℝ (L ∘ (f ∘ torusQuotient)) x _ = _
  rw [(L.hasFDerivAt.comp x (d_lift hf x).hasFDerivAt).fderiv]
  rfl

theorem sliceDerivative_bilin {g : Tor3 → F} (hf : Smooth 1 f) (hg : Smooth 1 g)
    (B : E →L[ℝ] F →L[ℝ] G) (i) (y) :
    sliceDerivative i (fun z => B (f z) (g z)) y =
      B (sliceDerivative i f y) (g y) + B (f y) (sliceDerivative i g y) := by
  obtain ⟨x, rfl⟩ := torusQuotient_surjective y
  simp only [sliceDerivative_twrap]
  change fderiv ℝ (fun z => (B ∘ (f ∘ torusQuotient)) z ((g ∘ torusQuotient) z)) x _ = _
  rw [((B.hasFDerivAt.comp x (d_lift hf x).hasFDerivAt).clm_apply
    (d_lift hg x).hasFDerivAt).fderiv]
  rw [add_comm]
  rfl

/-! ### Integration and Fourier formulas -/

open Sobolev MeasureTheory

private theorem cf_diff_aux (hf : ContDiff ℝ 1 (f ∘ torusQuotient)) (v : Fin 3 → ℝ) (n) :
    hartleyCoefficient (fun y => diff f y v) n = -casFreq n v • hartleyCoefficient f (-n) := by
  let D (v : Fin 3 → ℝ) (y) := diff f y v
  have hc (v) : Continuous (D v) := by
    refine continuous_of_continuous_lift ?_
    simpa only [D, Function.comp_def, diff_twrap] using
      (hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  let L : (Fin 3 → ℝ) →ₗ[ℝ] E := {
    toFun v := hartleyCoefficient (D v) n
    map_add' v w := by
      rw [show D (v+w) = D v + D w by ext; simp [D], hartleyCoefficient_add (hc v) (hc w)]
      rfl
    map_smul' c v := by
      rw [show D (c • v) = c • D v by ext; simp [D], hartleyCoefficient_smul]
      rfl }
  have he : L = (-(casFreq n).toLinearMap).smulRight (hartleyCoefficient f (-n)) := by
    ext i
    change hartleyCoefficient (D (Pi.single i 1)) n = -casFreq n (Pi.single i 1) • _
    rw [casFreq_single]
    refine hartleyCoefficient_partial i (continuous_of_continuous_lift hf.continuous) (hc _) ?_ n
    intro y
    obtain ⟨x, rfl⟩ := torusQuotient_surjective y
    dsimp only [D]
    rw [diff_twrap]
    exact hasDerivAt_axis (hf.differentiable (by simp) x).hasFDerivAt i
  exact DFunLike.congr_fun he v

/-- The Hartley coefficient of a derivative. -/
theorem cf_sliceDerivative (hf : Smooth 1 f) (i) (n) :
    hartleyCoefficient (sliceDerivative i f) n = -Boundary.freq n (Hexagonal.e i) • hartleyCoefficient f (-n) := by
  unfold sliceDerivative
  rw [cf_diff_aux (contDiff_lift_of_smooth hf)]
  simp [Boundary.freq, casFreq_apply, Finset.mul_sum, mul_assoc]

theorem integral_sliceDerivative (hf : Smooth 1 f) (i) : (∫ y, sliceDerivative i f y) = 0 := by
  simpa [hartleyCoefficient] using cf_sliceDerivative hf i 0

theorem integral_bilin_sliceDerivative {g : Tor3 → F} (hf : Smooth 1 f) (hg : Smooth 1 g)
    (B : E →L[ℝ] F →L[ℝ] G) (i) :
    (∫ y, B (f y) (sliceDerivative i g y)) = -∫ y, B (sliceDerivative i f y) (g y) := by
  have f' := contDiff_lift_of_smooth hf
  have g' := contDiff_lift_of_smooth hg
  have h₁ : Continuous (fun y => B (sliceDerivative i f y) (g y)) :=
    (B.continuous.comp (continuous_sliceDerivative hf i)).clm_apply
      (continuous_of_continuous_lift g'.continuous)
  have h₂ : Continuous (fun y => B (f y) (sliceDerivative i g y)) :=
    (B.continuous.comp (continuous_of_continuous_lift f'.continuous)).clm_apply
      (continuous_sliceDerivative hg i)
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← integral_add (integrable_torus h₁) (integrable_torus h₂)]
  simp_rw [← sliceDerivative_bilin hf hg]
  let p y := B (f y) (g y)
  have hp : ContDiff ℝ 1 (p ∘ torusQuotient) := (B.contDiff.comp f').clm_apply g'
  change (∫ y, diff p y (Hexagonal.e i)) = 0
  simpa [hartleyCoefficient, casFreq_apply] using cf_diff_aux hp (Hexagonal.e i) 0

open scoped InnerProductSpace

theorem integral_inner_sliceDerivative {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f g : Tor3 → V} (hf : Smooth 1 f) (hg : Smooth 1 g) (i) :
    (∫ y, ⟪f y, sliceDerivative i g y⟫_ℝ) = -∫ y, ⟪sliceDerivative i f y, g y⟫_ℝ :=
  integral_bilin_sliceDerivative hf hg (innerSL ℝ) i

end Yamabe.TorusCap

end

end

end OAI
