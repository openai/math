module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaMatrix
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve
import Mathlib.NumberTheory.ModularForms.QExpansion


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

open UpperHalfPlane Metric Function.Periodic Filter ThetaGates SurfaceMetric
open scoped Topology MatrixGroups Matrix.Norms.Elementwise

variable {l : Level} {b : ThetaGates.Frame} {a : l.Half}

-- untwist the column multipliers, and descend at width w
private lemma untwist {w : ℝ} (hw : 0 < w)
    {f : ℍ → l.Cloud} {x m : l.Cloud} (hx : IsUnit x)
    (ht : Tendsto f atImInfty (𝓝 x))
    (ha : ∀ τ : ℍ, DifferentiableAt ℂ (f ∘ ofComplex) (τ : ℂ))
    (hunit : ∀ τ, IsUnit (f τ))
    (hshift : ∀ τ, f (w +ᵥ τ) = f τ * m) :
    ∃ u : ℂ → l.Cloud, DifferentiableOn ℂ u (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, IsUnit (u z)) ∧
      ∀ τ : ℍ, u (qParam w τ) = f τ := by
  have step : Tendsto (fun τ : ℍ => w +ᵥ τ) atImInfty atImInfty := by
    unfold atImInfty; rw [tendsto_comap_iff]
    simp only [Function.comp_def, vadd_im]
    exact tendsto_comap
  have fix : m = 1 := by
    apply hx.mul_left_cancel
    rw [mul_one]
    exact tendsto_nhds_unique (ht.mul tendsto_const_nhds)
      ((ht.comp step).congr (fun _ => hshift _))
  have per : Function.Periodic (f ∘ ofComplex) (w : ℂ) := by
    intro z
    rcases le_or_gt z.im 0 with h | h
    · simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos h,
        ofComplex_apply_of_im_nonpos (show (z + w).im ≤ 0 by simpa using h)]
    · have e : ofComplex (z + w) = w +ᵥ ofComplex z := by
        rw [ofComplex_apply_of_im_pos (by simpa using h), ofComplex_apply_of_im_pos h]
        apply UpperHalfPlane.ext
        exact add_comm z _
      rw [Function.comp_apply, Function.comp_apply, e, hshift, fix, mul_one]
  let u : ℂ → l.Cloud := fun z i => Matrix.of fun j k =>
    UpperHalfPlane.cuspFunction w (fun τ => f τ i j k) z
  have per' (i j k) : Function.Periodic ((fun τ => f τ i j k) ∘ ofComplex) (w : ℂ) :=
    fun z => congrArg (fun t : l.Cloud => t i j k) (per z)
  have hu (τ : ℍ) : u (qParam w τ) = f τ := funext fun i => Matrix.ext fun j k =>
    UpperHalfPlane.eq_cuspFunction τ hw.ne' (per' i j k)
  have du : DifferentiableOn ℂ u (ball 0 1) := by
    change DifferentiableOn ℂ (fun z i j k => u z i j k) _
    refine differentiableOn_pi.mpr fun i => differentiableOn_pi.mpr fun j =>
      differentiableOn_pi.mpr fun k => ?_
    refine differentiableOn_cuspFunction_ball hw (per' i j k)
      (fun τ => mdifferentiableAt_iff.mpr ?_) ?_
    · have d := ha τ
      change DifferentiableAt ℂ (fun z i j k => f (ofComplex z) i j k) (τ : ℂ) at d
      exact differentiableAt_pi.mp (differentiableAt_pi.mp (differentiableAt_pi.mp d i) j) k
    · change Tendsto (fun z i j k => f z i j k) _ _ at ht
      exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j) k).isBigO_one ℝ
  refine ⟨u, du, fun z hz => ?_, hu⟩
  rcases eq_or_ne z 0 with rfl|h
  · have hz : u 0 = x := tendsto_nhds_unique
      (((du.continuousOn.continuousAt (ball_mem_nhds _ zero_lt_one)).tendsto.comp
        (qParam_tendsto_atImInfty hw)).congr hu) ht
    rwa [hz]
  · let τ : ℍ := ⟨invQParam w z, im_invQParam_pos_of_norm_lt_one hw
      (mem_ball_zero_iff.mp hz) h⟩
    rw [← show qParam w τ = z from qParam_right_inv hw.ne' h, hu]
    exact hunit τ

public lemma dark_tail [Gates] {R : LevelThreeModel} {r : Roof R.p}
    (dark : ∀ γ ∈ R.kernel r, l.TrivialMonodromy b a γ.val)
    (s : LevelThreeCuspData R r) (p : s.I) (H : ℝ) :
    ∃ (poles : l.Rates) (u : ℂ → l.Cloud),
      poles.Charted b a (s.β p) ∧ DifferentiableOn ℂ u (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, IsUnit (u z)) ∧
      ∀ τ : ℍ, u (qParam (s.w p) τ) =
        l.gate b a (s.β p • τ) * fun f => poles.U *
          Matrix.diagonal (fun i => Complex.exp ((-(τ : ℂ) * Complex.I - H) * poles.r f i)) := by
  let h : ℝ := s.w p
  have hh : 0 < h := Nat.cast_pos.mpr (s.pos p)
  have per (τ : ℍ) : l.gate b a (s.β p • (h +ᵥ τ)) = l.gate b a (s.β p • τ) := by
    obtain ⟨δ, hδ, eq⟩ := (s.width p _).mp dvd_rfl
    have : δ.val • (s.β p • τ) = s.β p • (h +ᵥ τ) := by
      rw [eq, mul_smul, inv_smul_smul, mul_smul, modular_T_zpow_smul, Int.cast_natCast]
    rw [← this]
    exact Gates.const_dark l b a δ (dark δ hδ) _
  obtain ⟨c, v, chart, dv, vu, val⟩ :=
    Gates.tail l b a (s.β p) _ (Gates.den_pos l) dvd_rfl H
  let m : l.Cloud := fun f => Matrix.diagonal (fun i =>
    Complex.exp (-(h : ℂ) * Complex.I * c.r f i))
  let g : ℂ → l.Cloud := v ∘ qParam l.den
  have step (τ : ℍ) : g (h +ᵥ τ : ℍ) = g τ * m := by
    unfold g
    simp only [Function.comp_apply]
    rw [val, val, per, mul_assoc]
    congr 1
    funext f
    rw [Pi.mul_apply, mul_assoc]
    congr 1
    simp only [m, Matrix.diagonal_mul_diagonal, coe_vadd]
    congr 1
    funext i
    rw [← Complex.exp_add]
    congr 1
    ring
  have zero : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have pos : (0 : ℝ) < l.den := Nat.cast_pos.mpr (Gates.den_pos l)
  have inside (τ : ℍ) : qParam l.den τ ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (norm_qParam_lt_one pos τ.im_pos)
  have high : Tendsto (fun τ : ℍ => g τ) atImInfty (𝓝 (v 0)) :=
    (dv.continuousOn.continuousAt (ball_mem_nhds _ zero_lt_one)).tendsto.comp
      (qParam_tendsto_atImInfty pos)
  have diff (τ : ℍ) : DifferentiableAt ℂ ((fun z : ℍ => g z) ∘ ofComplex) (τ : ℂ) := by
    refine ((dv.differentiableAt (isOpen_ball.mem_nhds (inside τ))).comp (τ : ℂ)
      (differentiable_qParam _)).congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds τ.im_pos)]
      with z hz
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]
  obtain ⟨u, du, unit, eq⟩ := untwist hh (vu _ zero) high diff
    (fun τ => vu _ (inside τ)) step
  exact ⟨c, u, chart, du, unit, fun τ => (eq τ).trans (val τ)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
