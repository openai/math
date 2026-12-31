module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Abacus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Smoothing kernel

Interface for convolution on a finite dimensional space. We expose
bounded linear functionals supported in a small ball (value and
derivatives) and a bounded convergence property.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

open Metric

structure Mist (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  r : ℝ
  pos : 0 < r
  av : Abacus F
  d : F → Abacus F
  const (c) : av (fun _ => c) = c
  control : Controls av (closedBall 0 r)
  mono {f g} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ closedBall 0 r, f x ≤ g x) : av f ≤ av g
  deriv0 {f} (hf : Continuous f) (v : F) :
    HasDerivAt (fun t : ℝ => av (fun x => f (x + t • v))) (d v f) 0
  d_add (u v f) : d (u+v) f = d u f + d v f
  d_smul (c : ℝ) (v f) : d (c • v) f = c * d v f
  dc (v) : Controls (d v) (closedBall 0 r)
  vanish (f : ℝ → F → ℝ) (C : ℝ)
    (hf : ∀ᶠ h in 𝓝[>] 0, Continuous (f h) ∧ ∀ x ∈ closedBall 0 r, |f h x| ≤ C)
    (hz : ∀ x ∈ closedBall 0 r, ∀ᶠ h in 𝓝[>] 0, f h x = 0) :
    Tendsto (fun h => av (f h)) (𝓝[>] 0) (𝓝 0)

namespace Mist
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : Mist F)

theorem deriv_at {f : ℝ → F → ℝ} (t) (hf : Continuous (f t)) (v)
    (h : ∀ a x, f (t+a) x = f t (x + a • v)) :
    HasDerivAt (fun s => m.av (f s)) (m.d v (f t)) t := by
  have e (s : ℝ) : f s = fun x => f t (x + (s-t) • v) :=
    funext fun x => by simpa using h (s-t) x
  have d : HasDerivAt (fun a : ℝ => m.av (fun x => f t (x + a • v))) (m.d v (f t)) (t-t) := by
    rw [sub_self]; exact m.deriv0 hf v
  conv => enter [1,s,2]; rw [e s]
  simpa only [mul_one] using! d.comp (h := fun s => s-t) t ((hasDerivAt_id' t).sub_const t)

theorem deriv {f : F → ℝ} (hf : Continuous f) (v : F) (t : ℝ) :
    HasDerivAt (fun a : ℝ => m.av (fun x => f (x + a • v)))
      (m.d v (fun x => f (x + t • v))) t :=
  m.deriv_at (f := fun t x => f (x + t • v)) t (by fun_prop) v
    fun a x => by rw [add_comm t, add_smul, add_assoc]

theorem d_const (v c) : m.d v (fun _ => c) = 0 :=
  (m.deriv0 (f := fun _ => c) continuous_const v).unique (hasDerivAt_const ..)

theorem d_zero (f) : m.d 0 f = 0 := by simpa using m.d_smul 0 0 f

variable {X : Type*} [TopologicalSpace X] {f : X → F → ℝ}

@[fun_prop]
theorem cont_av (hf : Continuous fun z : X × F => f z.1 z.2) :
    Continuous (fun x => m.av (f x)) := m.control.continuous hf

@[fun_prop]
theorem cont_d (v) (hf : Continuous fun z : X × F => f z.1 z.2) :
    Continuous (fun x => m.d v (f x)) := (m.dc v).continuous hf

end Mist

namespace Abacus

variable {X : Type*} (L : Abacus X) (w : X → ℝ)

def weight : Abacus X where
  read f := L (fun x => w x * f x)
  add f g := by simp only [mul_add,L.add]
  mul c f := by simp only [← L.mul]; exact L.congr fun x => mul_left_comm ..

theorem controls_weight [TopologicalSpace X] {K : Set X} (h : Controls L K)
    (hw : Continuous w) :
    Controls (L.weight w) K := by
  obtain ⟨C,hC,b⟩ := h.bound
  obtain ⟨B,hB⟩ := h.compact.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨h.compact, C * |B|, by positivity, fun f hf c hc e => ?_⟩
  rw [mul_assoc]
  refine b _ (hw.mul hf) _ (by positivity) fun x hx => ?_
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (le_trans (hB x hx) (le_abs_self B)) (e x hx) (abs_nonneg _) (abs_nonneg _)

end Abacus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

section
variable [MeasurableSpace F] [BorelSpace F]
local notation "ν" => (Measure.addHaar : Measure F)

private theorem make_deriv (r : ℝ) (hr : 0 < r) (L : Abacus F)
    (hc : Controls L (closedBall 0 r))
    (hint : ∀ (f), Continuous f → L f = ∫ x in closedBall 0 r, f x ∂ν)
    (w : F → ℝ) (hw : ContDiff ℝ 1 w) (hw0 : ∀ x, r/2 ≤ ‖x‖ → w x = 0)
    (f : F → ℝ) (hf : Continuous f) (v : F) :
    HasDerivAt (fun t : ℝ => L (fun x => w x * f (x + t • v)))
      (L (fun x => fderiv ℝ w x (-v) * f x)) 0 := by
  have bw := hw.continuous
  have dw := hw.continuous_fderiv (by simp)
  have d : HasDerivAt (fun t : ℝ => L (fun x => w (x - t • v) * f x))
      (L (fun x => fderiv ℝ w (x - (0:ℝ) • v) (-v) * f x)) 0 := by
    refine hc.deriv (f' := fun t x => fderiv ℝ w (x - t • v) (-v) * f x)
      0 (by fun_prop) (fun t x => ?_)
    have e : HasDerivAt (fun t : ℝ => x - t • v) (-v) t := by
      simpa using! (((hasDerivAt_id' t).smul_const v).const_sub x)
    exact (((hw.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t e).mul_const _
  simp only [zero_smul, sub_zero] at d
  refine d.congr_of_eventuallyEq ?_
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ < r/2 :=
    (show Continuous (fun t : ℝ => ‖t • v‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hr))
  filter_upwards [ht] with t ht
  rw [hint _ (by fun_prop), hint _ (by fun_prop),
    setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa only [add_sub_cancel_right] using integral_add_right_eq_self (μ := ν)
      (fun x => w (x - t • v) * f x) (t • v)
  · intro x hx
    simp at hx
    rw [hw0 _ (by linarith [norm_sub_norm_le x (t • v)]), zero_mul]
  · intro x hx
    simp at hx
    rw [hw0 _ (by linarith), zero_mul]

private theorem make_mist (r : ℝ) (hr : 0 < r) : ∃ m : Mist F, m.r = r := by
  have hK : IsCompact (closedBall (0:F) r) := isCompact_closedBall ..
  have hi {f : F → ℝ} (hf : Continuous f) : IntegrableOn f (closedBall 0 r) ν :=
    hf.continuousOn.integrableOn_compact hK
  obtain ⟨L, hint⟩ := Abacus.extend (fun f => ∫ x in closedBall (0:F) r, f x ∂ν)
    (fun _ _ hf hg => integral_add (hi hf) (hi hg)) (fun _ _ _ => integral_const_mul ..)
  have hm (f g : F → ℝ) (hf : Continuous f) (hg : Continuous g)
      (h : ∀ x ∈ closedBall 0 r, f x ≤ g x) : L f ≤ L g := by
    rw [hint _ hf, hint _ hg]
    exact setIntegral_mono_on (hi hf) (hi hg) measurableSet_closedBall h
  have hc := controls_of_mono hK hm
  let B : ContDiffBump (0 : F) := ⟨r/4,r/2,by positivity,by linarith⟩
  let w := B.normed ν
  have bw (x) : 0 ≤ w x := B.nonneg_normed x
  have hw0 (x) (hx : r/2 ≤ ‖x‖) : w x = 0 := by
    rw [← Function.notMem_support]
    dsimp only [w]
    rw [B.support_normed_eq, mem_ball, dist_zero_right]
    exact not_lt.mpr hx
  have hw : ContDiff ℝ 1 w := B.contDiff_normed (n := 1)
  have cw := hw.continuous
  refine ⟨{ r := r
            pos := hr
            av := L.weight w
            d := fun v => L.weight (fun x => fderiv ℝ w x (-v))
            control := L.controls_weight w hc cw
            mono := fun hf hg h => hm _ _ (cw.mul hf) (cw.mul hg) fun x hx =>
              mul_le_mul_of_nonneg_left (h x hx) (bw x)
            deriv0 := fun hf => make_deriv r hr L hc hint w hw hw0 _ hf
            const := ?_
            d_add := ?_
            d_smul := ?_
            dc := fun v => L.controls_weight _ hc
              ((hw.continuous_fderiv (by simp)).clm_apply continuous_const)
            vanish := ?_ }, rfl⟩
  · intro c
    change L (fun x => w x * c) = c
    rw [L.mul', hint _ cw, setIntegral_eq_integral_of_forall_compl_eq_zero,
      show (∫ x, w x ∂ν) = 1 from B.integral_normed, one_mul]
    intro x hx
    simp at hx
    exact hw0 _ (by linarith)
  · intros
    simp only [Abacus.weight, neg_add, map_add, add_mul, Abacus.add]
  · intros
    simp only [Abacus.weight, ← smul_neg, map_smul, smul_eq_mul, mul_assoc, Abacus.mul]
  · intro f C hf hz
    have h : Tendsto (fun t => ∫ x in closedBall 0 r, w x * f t x ∂ν) (𝓝[>] 0)
        (𝓝 (∫ _ : F in closedBall 0 r, (0:ℝ) ∂ν)) := by
      have ae : ∀ᵐ x ∂(ν).restrict (closedBall 0 r), x ∈ closedBall 0 r :=
        ae_restrict_mem measurableSet_closedBall
      refine tendsto_integral_filter_of_dominated_convergence (fun x => w x * C)
        (hf.mono fun t ht => (cw.mul ht.1).aestronglyMeasurable) ?_
        (hi (cw.mul continuous_const)) ?_
      · filter_upwards [hf] with t ht
        filter_upwards [ae] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bw x)]
        exact mul_le_mul_of_nonneg_left (ht.2 x hx) (bw x)
      · filter_upwards [ae] with x hx
        exact tendsto_const_nhds.congr' ((hz x hx).mono fun t ht => by simp [ht])
    rw [integral_zero] at h
    exact h.congr' (hf.mono fun t ht => (hint _ (cw.mul ht.1)).symm)

end

theorem exists_mist (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (r : ℝ) (hr : 0 < r) : ∃ m : Mist F, m.r = r := by
  borelize F
  exact make_mist r hr
