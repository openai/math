module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz

/-!
# Local Montel arguments

* Locally uniform limits preserve analyticity.
* Pointwise ultralimits with joint local boundedness preserve analyticity;
  the limits are intrinsic and convergence joint (via Schwarz).

In finite-dimensional complex vector spaces. The local formulation is useful also
on manifolds with transition functions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Metric Set
open scoped Topology

variable {X E ι : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x : X} {s : Set X} {g : ι → X → E} {f : X → E}

/-- Weierstrass limit theorem. -/
theorem analyticOnNhd_of_limit [FiniteDimensional ℂ X] [CompleteSpace E]
    {l : Filter ι} [l.NeBot] (hf : TendstoLocallyUniformlyOn g f l s)
    (hg : ∀ᶠ i in l, DifferentiableOn ℂ (g i) s) (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s := by
  have hc := hf.continuousOn (hg.mono fun _ h ↦ h.continuousOn).frequently
  intro x hx
  refine analyticAt_of_lines ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  refine ⟨hc.continuousAt (hs.mem_nhds hy), fun v ↦ ?_⟩
  let φ (z : ℂ) := y + z • v
  have hd : Differentiable ℂ φ := by unfold φ; fun_prop
  have ho := hs.preimage hd.continuous
  have ht : MapsTo φ (φ ⁻¹' s) s := fun _ h ↦ h
  have hlim := (hf.comp φ ht hd.continuous.continuousOn).differentiableOn
    (hg.mono fun _ h ↦ h.comp hd.differentiableOn ht) ho
  exact hlim.differentiableAt (ho.mem_nhds (show φ 0 ∈ s by simpa [φ] using hy))

/-- Locally bounded holomorphic net with a pointwise limit at x: convergence
is joint in the point approaching x and net parameter. -/
theorem tendsto_joint_of_bdd {l : Filter ι} {C : ℝ} {a : E}
    (hb : ∀ᶠ p in l ×ˢ 𝓝 x, DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C)
    (ha : Tendsto (fun i ↦ g i x) l (𝓝 a)) :
    Tendsto (Function.uncurry g) (l ×ˢ 𝓝 x) (𝓝 a) := by
  obtain ⟨t, ht, u, hu, h⟩ := mem_prod_iff.mp hb
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hu
  have he := (tendsto_iff_dist_tendsto_zero.mp
    (show Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) from tendsto_snd)).const_mul ((C+C)/r)
  rw [mul_zero] at he
  refine (ha.comp tendsto_fst).congr_dist (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ he)
  filter_upwards [prod_mem_prod ht (ball_mem_nhds x hr)]
  rintro ⟨i, y⟩ ⟨hi, hy⟩
  have hz := fun z (hz : z ∈ ball x r) ↦ @h (i,z) ⟨hi, hr' hz⟩
  rw [dist_comm]
  exact Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun z h' ↦ (hz z h').1.differentiableWithinAt)
    (fun z h' ↦ (dist_le_norm_add_norm ..).trans <|
      add_le_add (hz z h').2 (hz x (mem_ball_self hr)).2)
    hy

/-- Joint convergence everywhere on an open set gives local uniform convergence. -/
theorem tendstoLocallyUniformlyOn_of_joint
    {A B : Type*} [TopologicalSpace A] [UniformSpace B] {g : ι → A → B} {f : A → B}
    {s : Set A} {l : Filter ι} [l.NeBot] (hs : IsOpen s)
    (h : ∀ x ∈ s, Tendsto (Function.uncurry g) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoLocallyUniformlyOn g f l s := by
  refine hs.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx ↦ ?_
  have hc : Tendsto f (𝓝 x) (𝓝 (f x)) := by
    refine (closed_nhds_basis _).tendsto_right_iff.mpr ?_
    rintro T ⟨hT, hc⟩
    have hTx : ∀ᶠ y in 𝓝 x, ∀ᶠ i in l, g i y ∈ T :=
      (((h x hx).comp tendsto_prod_swap).eventually (eventually_mem_set.mpr hT)).curry
    filter_upwards [hs.mem_nhds hx, hTx] with y hy hyt
    have ht : Tendsto (fun i ↦ g i y) l (𝓝 (f y)) :=
      (h y hy).comp (tendsto_id.prodMk tendsto_const_nhds)
    exact hc.mem_of_tendsto ht hyt
  exact ((hc.comp tendsto_snd).prodMk_nhds (h x hx)).mono_right (nhds_le_uniformity _)

theorem analyticAt_of_joint [FiniteDimensional ℂ X] [CompleteSpace E]
    {l : Filter ι} [l.NeBot]
    (hd : ∀ᶠ p in l ×ˢ 𝓝 x, DifferentiableAt ℂ (g p.1) p.2)
    (h : ∀ᶠ y in 𝓝 x, Tendsto (Function.uncurry g) (l ×ˢ 𝓝 y) (𝓝 (f y))) :
    AnalyticAt ℂ f x := by
  obtain ⟨t, ht, u, hu, hd⟩ := mem_prod_iff.mp hd
  obtain ⟨V, hV, hVo, hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hu h)
  have htend : TendstoLocallyUniformlyOn g f l V :=
    tendstoLocallyUniformlyOn_of_joint hVo (fun _ hy ↦ (hV hy).2)
  refine analyticOnNhd_of_limit htend ?_ hVo _ hx
  filter_upwards [ht] with i hi using fun y hy ↦
    (@hd (i,y) ⟨hi, (hV hy).1⟩).differentiableWithinAt

/-- Extract an ultralimit under eventual membership in a compact. -/
theorem tendsto_limUnder_compact {A : Type*} [TopologicalSpace A] [Nonempty A]
    {l : Ultrafilter ι} {f : ι → A} {K : Set A}
    (hK : IsCompact K) (hf : ∀ᶠ i in (l : Filter ι), f i ∈ K) :
    Tendsto f (l : Filter ι) (𝓝 (limUnder (l : Filter ι) f)) := by
  obtain ⟨x, _, hx⟩ := hK.ultrafilter_le_nhds' (l.map f) hf
  exact tendsto_nhds_limUnder ⟨x, hx⟩

variable [FiniteDimensional ℂ E] {l : Ultrafilter ι} {C : ℝ}

/-- Joint convergence to pointwise ultralimit. -/
theorem tendsto_ultralim
    (hb : ∀ᶠ p in (l : Filter ι) ×ˢ 𝓝 x,
      DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C) :
    Tendsto (Function.uncurry g) ((l : Filter ι) ×ˢ 𝓝 x)
      (𝓝 (limUnder (l : Filter ι) fun i ↦ g i x)) := by
  let := FiniteDimensional.proper ℂ E
  refine tendsto_joint_of_bdd hb
    (tendsto_limUnder_compact (isCompact_closedBall (0 : E) C) ?_)
  filter_upwards [hb.curry] with i hi
  simpa only [mem_closedBall, dist_zero_right] using hi.self_of_nhds.2

/-- Analyticity of pointwise ultralimit of locally bounded holomorphic functions. -/
theorem analyticAt_ultralim [FiniteDimensional ℂ X]
    (hb : ∀ᶠ p in (l : Filter ι) ×ˢ 𝓝 x,
      DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C) :
    AnalyticAt ℂ (fun y ↦ limUnder (l : Filter ι) fun i ↦ g i y) x := by
  let := FiniteDimensional.proper ℂ E
  refine analyticAt_of_joint (hb.mono fun _ h ↦ h.1) ?_
  obtain ⟨t, ht, u, hu, h⟩ := mem_prod_iff.mp hb
  filter_upwards [eventually_eventually_nhds.mpr hu] with y hy
  exact tendsto_ultralim (mem_prod_iff.mpr ⟨_, ht, u, hy, h⟩)

end OAI.NumberTheory.Transcendence.Analytic
