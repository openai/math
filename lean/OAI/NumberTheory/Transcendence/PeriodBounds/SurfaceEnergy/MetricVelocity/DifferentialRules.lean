module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DirichletDensity
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Rules for the metric differential

In our two-point convention (`HasMDAt`), existence at a point already
means a continuous seminorm. And we have a chain rule for
precomposition with differentiable maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open Set Filter
open scoped Topology NNReal

universe u
variable {E : Type u} {F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

variable {f : E → X} {g : E → Y} {p q : E → ℝ} {x : E}
variable {ι : Type*} {l : Filter ι} {r : ι → ℝ}

private theorem tends_pos (hr : Tendsto r l (𝓝[>] 0)) : ∀ᶠ i in l, 0 < r i :=
  hr.eventually self_mem_nhdsWithin

namespace HasMDAt

theorem tendsto (h : HasMDAt f p x)
    (hr : Tendsto r l (𝓝[>] 0))
    {u v : ι → E} {a b : E} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun i => dist (f (x + r i • u i)) (f (x + r i • v i)) / r i)
      l (𝓝 (p (a - b))) := by
  simpa only [Function.comp_def] using (h a b).comp (hr.prodMk (hu.prodMk_nhds hv))

/-- Criterion with independent direction families on one testing filter. -/
theorem of_tendsto
    (h : ∀ {α : Type u} {L : Filter α} {r : α → ℝ} {u v : α → E} {a b : E},
      Tendsto r L (𝓝[>] 0) → Tendsto u L (𝓝 a) → Tendsto v L (𝓝 b) →
      Tendsto (fun i => dist (f (x + r i • u i)) (f (x + r i • v i)) / r i)
        L (𝓝 (p (a - b)))) :
    HasMDAt f p x := by
  intro a b
  rw [nhds_prod_eq]
  exact h tendsto_fst (tendsto_fst.comp tendsto_snd) (tendsto_snd.comp tendsto_snd)

theorem tendsto_of (h : HasMDAt f p x)
    (hr : Tendsto r l (𝓝[>] 0))
    {y z : ι → E} {a b : E}
    (hy : Tendsto (fun i => (r i)⁻¹ • (y i - x)) l (𝓝 a))
    (hz : Tendsto (fun i => (r i)⁻¹ • (z i - x)) l (𝓝 b)) :
    Tendsto (fun i => dist (f (y i)) (f (z i)) / r i) l (𝓝 (p (a - b))) := by
  refine (h.tendsto hr hy hz).congr' ?_
  filter_upwards [tends_pos hr] with i hi
  simp only [smul_inv_smul₀ hi.ne', add_sub_cancel]

theorem fixed (h : HasMDAt f p x) (u v : E) :
    Tendsto (fun r : ℝ => dist (f (x + r • u)) (f (x + r • v)) / r)
      (𝓝[>] 0) (𝓝 (p (u - v))) :=
  h.tendsto tendsto_id tendsto_const_nhds tendsto_const_nhds

theorem speed (h : HasMDAt f p x) (u : E) :
    Tendsto (fun r : ℝ => dist (f (x + r • u)) (f x) / r)
      (𝓝[>] 0) (𝓝 (p u)) := by
  simpa only [sub_zero, smul_zero, add_zero] using h.fixed u 0

theorem speed_iff (h : HasMDAt f p x) (u : E) {d : ℝ} :
    Tendsto (fun r : ℝ => dist (f (x + r • u)) (f x) / r) (𝓝[>] 0) (𝓝 d) ↔ d = p u :=
  ⟨fun hd => tendsto_nhds_unique hd (h.speed u), fun hd => hd ▸ h.speed u⟩

theorem unique (h : HasMDAt f p x) (h' : HasMDAt f q x) : p = q :=
  funext fun u => tendsto_nhds_unique (h.speed u) (h'.speed u)

theorem nonneg (h : HasMDAt f p x) (u : E) : 0 ≤ p u :=
  ge_of_tendsto (h.speed u) <| mem_of_superset self_mem_nhdsWithin
    (fun _ (hr : 0 < _) => div_nonneg dist_nonneg hr.le)

theorem zero (h : HasMDAt f p x) : p 0 = 0 := by
  symm
  rw [← h.speed_iff]
  simp

theorem neg (h : HasMDAt f p x) (u : E) : p (-u) = p u := by
  rw [← zero_sub]
  refine tendsto_nhds_unique (h.fixed 0 u) ((h.speed u).congr fun r => ?_)
  rw [smul_zero, add_zero, dist_comm]

theorem add_le (h : HasMDAt f p x) (u v : E) : p (u + v) ≤ p u + p v := by
  have hv := h.fixed (u + v) v
  rw [add_sub_cancel_right] at hv
  refine le_of_tendsto_of_tendsto (h.speed (u + v)) (hv.add (h.speed v)) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hr.le

private theorem smul_pos (h : HasMDAt f p x) {c : ℝ} (hc : 0 < c) (u : E) :
    p (c • u) = c * p u := by
  have t : Tendsto (c * ·) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero hc).ge
  symm
  rw [← h.speed_iff]
  refine (((h.speed u).comp t).const_mul c).congr fun r => ?_
  simp only [Function.comp_apply]
  rw [mul_comm c r, mul_smul, div_mul_eq_div_div, mul_div_cancel₀ _ hc.ne']

theorem smul (h : HasMDAt f p x) (c : ℝ) (u : E) :
    p (c • u) = |c| * p u := by
  rcases lt_trichotomy c 0 with h' | rfl | h'
  · rw [abs_of_neg h', ← h.smul_pos (neg_pos.mpr h'), neg_smul, h.neg]
  · rw [zero_smul, h.zero, abs_zero, zero_mul]
  · rw [abs_of_pos h', h.smul_pos h']

/-- Bundle the speed function. -/
def seminorm (h : HasMDAt f p x) : Seminorm ℝ E where
  toFun := p
  map_zero' := h.zero
  add_le' := h.add_le
  neg' := h.neg
  smul' := h.smul

theorem seminorm_apply (h : HasMDAt f p x) (u : E) : h.seminorm u = p u := rfl

theorem continuous (h : HasMDAt f p x) : Continuous p := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hu : Tendsto
      (fun a : E × ℝ => dist (f (x + a.2 • a.1)) (f x) / a.2)
      (𝓝 u ×ˢ 𝓝[>] 0) (𝓝 (p u)) := by
    simpa only [smul_zero, add_zero, sub_zero] using
      h.tendsto (l := 𝓝 u ×ˢ 𝓝[>] 0) tendsto_snd tendsto_fst (tendsto_const_nhds (x := 0))
  refine (closed_nhds_basis _).tendsto_right_iff.mpr ?_
  rintro s ⟨hs, hc⟩
  filter_upwards [(hu.eventually (eventually_mem_set.mpr hs)).curry] with v hv
  exact hc.mem_of_tendsto (h.speed v) hv

theorem tendstoLocallyUniformly (h : HasMDAt f p x) :
    TendstoLocallyUniformly
      (fun r : ℝ => fun a : E × E => dist (f (x + r • a.1)) (f (x + r • a.2)) / r)
      (fun a => p (a.1 - a.2)) (𝓝[>] 0) := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  rintro ⟨u,v⟩
  apply Tendsto.mono_right _ (nhds_le_uniformity (p (u - v)))
  exact (((h.continuous.comp (continuous_fst.sub continuous_snd)).tendsto _).comp
    tendsto_snd).prodMk_nhds (h u v)

theorem tendstoUniformlyOn (h : HasMDAt f p x) {K : Set (E × E)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun r : ℝ => fun a : E × E => dist (f (x + r • a.1)) (f (x + r • a.2)) / r)
      (fun a => p (a.1 - a.2)) (𝓝[>] 0) K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    h.tendstoLocallyUniformly.tendstoLocallyUniformlyOn

private theorem tends_smul (hr : Tendsto r l (𝓝[>] 0))
    {u : ι → E} {a : E} (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun i => r i • u i) l (𝓝 0) := by
  simpa only [zero_smul] using (hr.mono_right nhdsWithin_le_nhds).smul hu

private theorem tends_shift (x : E) (hr : Tendsto r l (𝓝[>] 0))
    {u : ι → E} {a : E} (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun i => x + r i • u i) l (𝓝 x) := by
  simpa only [add_zero] using (tends_smul hr hu).const_add x

theorem scale (h : HasMDAt f p x) {c : ℝ}
    (hs : ∀ᶠ a in 𝓝 (x,x), dist (g a.1) (g a.2) = c * dist (f a.1) (f a.2)) :
    HasMDAt g (fun u => c * p u) x := by
  refine of_tendsto fun hr hu hv => ?_
  refine ((h.tendsto hr hu hv).const_mul c).congr' ?_
  filter_upwards [((tends_shift x hr hu).prodMk_nhds
    (tends_shift x hr hv)).eventually hs] with i hi
  rw [hi, mul_div_assoc]

theorem congr_of_dist (h : HasMDAt f p x)
    (hs : ∀ᶠ a in 𝓝 (x,x), dist (g a.1) (g a.2) = dist (f a.1) (f a.2)) :
    HasMDAt g p x := by
  simpa only [one_mul] using h.scale (c := 1) (g := g) (by simpa only [one_mul] using hs)

theorem congr (h : HasMDAt f p x) {f' : E → X} (hf : f' =ᶠ[𝓝 x] f) :
    HasMDAt f' p x := by
  apply h.congr_of_dist
  rw [nhds_prod_eq]
  filter_upwards [hf.prod_mk hf] with a ha
  rw [ha.1, ha.2]

theorem congr_speed (h : HasMDAt f p x) (hq : ∀ u, p u = q u) :
    HasMDAt f q x := (funext hq : p = q) ▸ h

theorem isometry_comp (h : HasMDAt f p x) {φ : X → Y} (hφ : Isometry φ) :
    HasMDAt (φ ∘ f) p x :=
  h.congr_of_dist (.of_forall fun _ => hφ.dist_eq _ _)

theorem le (h : HasMDAt f p x) (hg : HasMDAt g q x)
    (hs : ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ dist (g y) (g x)) (u : E) :
    p u ≤ q u := by
  refine le_of_tendsto_of_tendsto (h.speed u) (hg.speed u) ?_
  filter_upwards [self_mem_nhdsWithin, (tends_shift x tendsto_id tendsto_const_nhds).eventually hs]
    with r (hr : 0 < r) h'
  exact div_le_div_of_nonneg_right h' hr.le

theorem const (x : E) (c : X) : HasMDAt (fun _ => c) (fun _ => 0) x := by
  intro u v
  simp

theorem of_dist_zero
    (hf : ∀ᶠ a in 𝓝 (x,x), dist (f a.1) (f a.2) = 0) :
    HasMDAt f (fun _ => 0) x :=
  (const x (f x)).congr_of_dist (by simpa using hf)

theorem bound (h : HasMDAt f p x) {K : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ K * dist y x) (u : E) :
    p u ≤ K * ‖u‖ := by
  refine le_of_tendsto (h.speed u) ?_
  filter_upwards [self_mem_nhdsWithin,
    (tends_shift x tendsto_id (tendsto_const_nhds (x := u))).eventually hf] with r (hr : 0 < r) h'
  rw [div_le_iff₀ hr, mul_right_comm]
  simpa only [id_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
    ← mul_assoc] using h'

theorem lipschitz_bound (h : HasMDAt f p x) {K : ℝ≥0} {s : Set E}
    (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) (u : E) :
    p u ≤ K * ‖u‖ :=
  h.bound (mem_of_superset hs (fun _ hy => hf.dist_le_mul _ hy _ (mem_of_mem_nhds hs))) u

theorem slope {g : E → F} {d : E →L[ℝ] F} (h : HasFDerivAt g d x)
    (hr : Tendsto r l (𝓝[>] 0))
    {u : ι → E} {a : E} (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun i => (r i)⁻¹ • (g (x + r i • u i) - g x)) l (𝓝 (d a)) := by
  refine h.hasFDerivWithinAt.lim (s := univ) (tends_smul hr hu) (.of_forall fun _ => trivial) ?_
  exact hu.congr' ((tends_pos hr).mono fun i hi => (inv_smul_smul₀ hi.ne' _).symm)

theorem comp_hasFDerivAt {g : F → E} {d : F →L[ℝ] E} {y : F}
    (h : HasMDAt f p (g y)) (hg : HasFDerivAt g d y) :
    HasMDAt (f ∘ g) (fun u => p (d u)) y := by
  refine of_tendsto fun hr hu hv => ?_
  simpa only [map_sub, Function.comp_apply] using
    h.tendsto_of hr (slope hg hr hu) (slope hg hr hv)

protected theorem id (x : E) : HasMDAt id (fun u => ‖u‖) x := by
  refine of_tendsto fun hr hu hv => ?_
  refine (hu.sub hv).norm.congr' ?_
  filter_upwards [tends_pos hr] with i hi
  simp only [id_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hi.le, mul_div_cancel_left₀ _ hi.ne']

theorem of_hasFDerivAt {g : E → F} {d : E →L[ℝ] F} (h : HasFDerivAt g d x) :
    HasMDAt g (fun v => ‖d v‖) x :=
  (HasMDAt.id _).comp_hasFDerivAt h

theorem hasQAt (h : HasMDAt f p x) : HasQAt f (fun u => p u ^ 2) x :=
  ⟨fun _ => sq_nonneg _, h.congr_speed (fun u => (Real.sqrt_sq (h.nonneg u)).symm)⟩

end HasMDAt

namespace HasQAt

theorem nonneg (h : HasQAt f q x) : ∀ u, 0 ≤ q u := h.1

theorem hasMDAt (h : HasQAt f q x) : HasMDAt f (fun u => √(q u)) x := h.2

theorem tendsto_sq (h : HasQAt f q x)
    (hr : Tendsto r l (𝓝[>] 0))
    {u v : ι → E} {a b : E} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun i => (dist (f (x + r i • u i)) (f (x + r i • v i)) / r i) ^ 2)
      l (𝓝 (q (a - b))) := by
  simpa only [Real.sq_sqrt (h.nonneg _)] using (h.hasMDAt.tendsto hr hu hv).pow 2

theorem speed_sq (h : HasQAt f q x) (u : E) :
    Tendsto (fun r : ℝ => (dist (f (x + r • u)) (f x) / r) ^ 2)
      (𝓝[>] 0) (𝓝 (q u)) := by
  simpa only [Real.sq_sqrt (h.nonneg _)] using (h.hasMDAt.speed u).pow 2

theorem unique (h : HasQAt f p x) (h' : HasQAt f q x) : p = q :=
  funext fun u => tendsto_nhds_unique (h.speed_sq u) (h'.speed_sq u)

theorem congr (h : HasQAt f q x) {f' : E → X} (hf : f' =ᶠ[𝓝 x] f) :
    HasQAt f' q x :=
  ⟨h.nonneg, h.hasMDAt.congr hf⟩

theorem congr_q (h : HasQAt f p x) (hq : ∀ u, p u = q u) : HasQAt f q x :=
  (funext hq : p = q) ▸ h

theorem comp_hasFDerivAt {g : F → E} {d : F →L[ℝ] E} {y : F}
    (h : HasQAt f q (g y)) (hg : HasFDerivAt g d y) :
    HasQAt (f ∘ g) (fun u => q (d u)) y :=
  ⟨fun _ => h.nonneg _, h.hasMDAt.comp_hasFDerivAt hg⟩

theorem scale (h : HasQAt f q x) {c : ℝ}
    (hs : ∀ᶠ a in 𝓝 (x,x), dist (g a.1) (g a.2) = c * dist (f a.1) (f a.2)) :
    HasQAt g (fun u => c ^ 2 * q u) x :=
  (h.hasMDAt.scale hs).hasQAt.congr_q fun u => by rw [mul_pow, Real.sq_sqrt (h.nonneg u)]

theorem isometry_comp (h : HasQAt f q x) {φ : X → Y} (hφ : Isometry φ) :
    HasQAt (φ ∘ f) q x :=
  ⟨h.nonneg, h.hasMDAt.isometry_comp hφ⟩

theorem le (h : HasQAt f p x) (hg : HasQAt g q x)
    (hs : ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ dist (g y) (g x)) (u : E) :
    p u ≤ q u :=
  (Real.sqrt_le_sqrt_iff (hg.nonneg u)).mp (h.hasMDAt.le hg.hasMDAt hs u)

theorem bound (h : HasQAt f q x) {K : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ K * dist y x) (u : E) :
    q u ≤ K ^ 2 * ‖u‖ ^ 2 := by
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.hasMDAt.bound hf u) 2
  rwa [Real.sq_sqrt (h.nonneg u), mul_pow] at this

end HasQAt

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
