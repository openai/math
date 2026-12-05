module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OAI

/-!
An inverse-function-theorem trick for development of paths with
prescribed velocity. The unknown is the ordinary velocity `z = y'`,
while the datum is the velocity `t ↦ ω(y t) (z t)` in a moving coframe.
The relation between the two is a local diffeomorphism on continuous
functions. In particular it follows that, for prescribed continuous
velocity sufficiently small, there is a solution whose endpoint depends
smoothly on that velocity. We only need existence, not uniqueness here.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Yamabe.Manifolds.Velocity

universe u

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def applyCLM : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F))
    (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
    ({ toFun := fun f =>
        { toFun := fun x => ⟨_, f.continuous.clm_apply x.continuous⟩
          map_add' := by intro x y; ext k; exact map_add (f k) _ _
          map_smul' := by intro r x; ext k; exact map_smul (f k) r _ }
       map_add' := by intros; ext; rfl
       map_smul' := by intros; ext; rfl } : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F))
    1 fun (f : C(K, E →L[ℝ] F)) (x : C(K, E)) => by
      rw [one_mul]
      refine (ContinuousMap.norm_le (_ : C(K, F))
        (mul_nonneg (norm_nonneg f) (norm_nonneg x))).mpr fun k => ?_
      exact ((f k).le_opNorm (x k)).trans
        (mul_le_mul (f.norm_coe_le_norm k) (x.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _))

@[simp] theorem applyCLM_apply (f : C(K, E →L[ℝ] F)) (x : C(K, E)) (k : K) :
    applyCLM f x k = f k (x k) := by rfl

/-- Prove a differentiation rule after evaluation at points. -/
theorem hasFDerivAt_of_eval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → C(K, F)} {d : X → X →L[ℝ] C(K, F)}
    (hc : Continuous d)
    (hd : ∀ k x, HasFDerivAt (fun y => f y k)
      (ContinuousMap.evalCLM ℝ k ∘L d x) x)
    (x : X) :
    HasFDerivAt f (d x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro e he
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) _ he
  filter_upwards [Metric.ball_mem_nhds (0 : X) hr] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg y))).mpr fun k => ?_
  have hy' : x + y ∈ Metric.ball x r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := ContinuousMap.evalCLM ℝ k ∘L d x)
    (C := e)
    (fun z _ => (hd k z).hasFDerivWithinAt)
    ?_ (Metric.mem_ball_self hr) hy'
  · rw [add_sub_cancel_left] at this
    exact this
  · intro z hz
    have h : ‖d z - d x‖ ≤ e := by rw [← dist_eq_norm]; exact (hb hz).le
    refine ContinuousLinearMap.opNorm_le_bound _ he.le fun v => ?_
    exact (ContinuousMap.norm_coe_le_norm ((d z - d x) v) k).trans
      ((d z - d x).le_of_opNorm_le h v)
private theorem contDiff_comp_nat {n : ℕ} (f : C(E, F)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (f.comp : C(K, E) → C(K, F)) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact f.continuous_postcomp
  | succ n ih =>
    rw [Nat.cast_succ] at *
    obtain ⟨g, hg, hd⟩ := contDiff_succ_iff_hasFDerivAt.mp hf
    let gc : C(E, E →L[ℝ] F) := ⟨g, hg.continuous⟩
    have hc : ContDiff ℝ n (fun x : C(K, E) => applyCLM (gc.comp x)) := by
      have ha : ContDiff ℝ n (applyCLM (K := K) (E := E) (F := F)) := by
        exact ContinuousLinearMap.contDiff _
      exact ha.comp (ih gc hg)
    refine contDiff_succ_iff_hasFDerivAt.mpr
      ⟨_, hc, hasFDerivAt_of_eval hc.continuous ?_⟩
    intro k x
    exact (hd (x k)).comp x ((ContinuousMap.evalCLM ℝ k).hasFDerivAt)

/-- Smoothness of pointwise composition. -/
theorem contDiff_comp {n : ℕ∞} (f : C(E, F)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (f.comp : C(K, E) → C(K, F)) := by
  cases n with
  | top => exact contDiff_infty.mpr fun i => contDiff_comp_nat f (contDiff_infty.mp hf i)
  | coe n =>
    simpa using contDiff_comp_nat (K := K) (n := n) f (by simpa using hf)
open scoped unitInterval

private def onLine (z : C(I, E)) (t : ℝ) : E := z (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ E] in
private theorem onLine_c (z : C(I, E)) : Continuous (onLine z) :=
  z.continuous.comp (by fun_prop)

private def primitive (z : C(I, E)) (t : ℝ) : E := ∫ s in 0..t, onLine z s

variable [CompleteSpace E]

private theorem primitive_deriv (z : C(I, E)) (t : ℝ) :
    HasDerivAt (primitive z) (onLine z t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((onLine_c z).intervalIntegrable _ _)
    ((onLine_c z).stronglyMeasurableAtFilter _ _)
    (onLine_c z).continuousAt

private theorem primitive_cd (z : C(I, E)) :
    ContDiff ℝ 1 (primitive z) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun t => (primitive_deriv z t).differentiableAt, ?_⟩
  rw [show deriv (primitive z) = onLine z from funext fun t => (primitive_deriv z t).deriv]
  exact onLine_c z

private def primitiveLin : C(I, E) →ₗ[ℝ] C(I, E) where
  toFun z := ⟨_, (primitive_cd z).continuous.comp continuous_subtype_val⟩
  map_add' x y := by
    ext t
    exact intervalIntegral.integral_add
      ((onLine_c x).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      ((onLine_c y).intervalIntegrable _ _)
  map_smul' a z := by
    ext t
    exact intervalIntegral.integral_smul a (onLine z)
private def primitiveCLM : C(I, E) →L[ℝ] C(I, E) :=
  primitiveLin.mkContinuous 1 fun z => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun t => ?_
    change ‖∫ s in (0 : ℝ)..t, onLine z s‖ ≤ _
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖z‖) (fun _ _ => z.norm_coe_le_norm _)).trans ?_
    rw [sub_zero, abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_right (norm_nonneg z) t.property.2

private theorem inv_local {f : E → E} (hf : ContDiff ℝ ∞ f)
    (hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0) :
    ∃ g : E → E, ∀ᶠ y in 𝓝 (f 0), ContDiffAt ℝ ∞ g y ∧ f (g y) = y := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hd hn
  have h0 : (0 : E) ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd hn
  have hy : e 0 ∈ e.target := e.map_source h0
  have t : Tendsto e.symm (𝓝 (e 0)) (𝓝 0) := by
    simpa only [ContinuousAt, e.left_inv h0] using e.symm.continuousAt hy
  have hn' : ∀ᶠ x in 𝓝 0, fderiv ℝ f x ∈ range (ContinuousLinearEquiv.toContinuousLinearMap (R₁ := ℝ)) := by
    apply (hf.continuous_fderiv hn).continuousAt
    apply ContinuousLinearEquiv.isOpen.mem_nhds
    exact ⟨_, hd.fderiv.symm⟩
  refine ⟨e.symm, ?_⟩
  filter_upwards [t.eventually hn', e.open_target.mem_nhds hy] with y d m
  obtain ⟨r, hr⟩ := d
  refine ⟨e.contDiffAt_symm (f₀' := r) m ?_ hf.contDiffAt, e.right_inv m⟩
  rw [hr]
  exact (hf.differentiable hn _).hasFDerivAt

private theorem invert_law {φ : E → E →L[ℝ] E}
    (hc : ContDiff ℝ ∞ φ) (h₀ : φ 0 = ContinuousLinearMap.id ℝ E) :
    ∃ g : E → E, ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ g y ∧ φ (g y) (g y) = y := by
  have hd := ((hc.differentiable (by simp)) 0).hasFDerivAt.clm_apply (hasFDerivAt_id _)
  rw [id_eq, map_zero, add_zero, h₀] at hd
  simpa only [id_eq, map_zero] using inv_local (hc.clm_apply contDiff_id) hd

/-- Solve a sufficiently small prescribed-velocity problem.
The endpoint depends smoothly on the datum. -/
theorem solve {w : E → E →L[ℝ] E} (hw : ContDiff ℝ ∞ w)
    (h₀ : w 0 = ContinuousLinearMap.id ℝ E) :
    ∃ finish : C(I, E) → E, ∀ᶠ a in 𝓝 0,
      ContDiffAt ℝ ∞ finish a ∧
      ∃ y : ℝ → E, ContDiff ℝ 1 y ∧ y 0 = 0 ∧ y 1 = finish a ∧
        ∀ t : I, w (y t) (deriv y t) = a t := by
  let k : C(E, E →L[ℝ] E) := ⟨w, hw.continuous⟩
  let u : C(I, E) →L[ℝ] C(I, E) := primitiveCLM
  let φ (z : C(I, E)) := applyCLM (k.comp (u z))

  have hc : ContDiff ℝ ∞ φ := by
    have hu : ContDiff ℝ ∞ u := ContinuousLinearMap.contDiff _
    have ha : ContDiff ℝ ∞ (applyCLM (E := E) (F := E) (K := I)) :=
      ContinuousLinearMap.contDiff _
    exact ha.comp ((contDiff_comp k hw).comp hu)
  have hz : φ 0 = ContinuousLinearMap.id ℝ _ := by
    ext z t
    simp only [φ, map_zero, applyCLM_apply]
    change w 0 (z t) = z t
    rw [h₀]
    rfl
  obtain ⟨g, hg⟩ := invert_law hc hz
  let L := ContinuousMap.evalCLM ℝ 1 ∘L u
  refine ⟨L ∘ g, ?_⟩
  filter_upwards [hg] with a ha
  refine ⟨L.contDiff.contDiffAt.comp _ ha.1, primitive (g a), primitive_cd _,
    by simp [primitive], rfl, ?_⟩
  intro t
  rw [(primitive_deriv ..).deriv, onLine, projIcc_of_mem _ t.property]
  exact DFunLike.congr_fun ha.2 t

end Yamabe.Manifolds.Velocity

end

end

end OAI
