module
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation
public import OAI.Analysis.Harmonic.Disc
public import Mathlib.Analysis.Complex.OpenMapping

/-!
# Disk interpolation

Any W center supplies a candidate filling, continuous on the closed disk,
by moving the center via Möbius. In a DiskSpace it obeys the full disk law.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

open Metric MeasureTheory

variable {X Y Z : Type*} [MetricSpace X] [WSpace X]
  [MetricSpace Y] [WSpace Y] [MetricSpace Z] [WSpace Z]

local notation "D" => closedBall (0:ℂ) 1
local notation "B" => ball (0:ℂ) 1

/-- Extend a loop to the closed disk; outside it use the value at 1. -/
def fill (u : C(Circle, X)) (z : ℂ) : X := by
  classical
  exact if h : z ∈ B then wCenter (u.comp (discMove.circle z h))
    else if h : z ∈ sphere 0 1 then u ⟨z, h⟩ else u 1

theorem fill_eq {z : ℂ} (hz : z ∈ B) (u : C(Circle, X)) :
    fill u z = wCenter (u.comp (discMove.circle z hz)) := by
  rw [fill, dite_eq_left hz]

@[simp] theorem fill_zero (u : C(Circle, X)) : fill u 0 = wCenter u := by
  rw [fill_eq (mem_ball_self one_pos)]
  congr 1
  ext z
  change u _ = u z
  congr 1
  exact Subtype.ext (discMove.zero z)

@[simp] theorem fill_circle (u : C(Circle, X)) (z : Circle) :
    fill u z = u z := by
  have hz : (z:ℂ) ∉ B := by simp
  rw [fill, dite_eq_right hz, dite_eq_left (show (z:ℂ) ∈ sphere 0 1 from z.property)]
  rfl

theorem disk_cases {z : ℂ} (hz : z ∈ D) : z ∈ B ∨ ∃ w : Circle, z = w := by
  rcases lt_or_eq_of_le (mem_closedBall.mp hz) with h|h
  · exact .inl h
  · exact .inr ⟨⟨z,h⟩,rfl⟩

theorem dist_fill_le {z : ℂ} (hz : z ∈ D) (u v : C(Circle, X)) :
    dist (fill u z) (fill v z) ≤ dist u v := by
  rcases disk_cases hz with h|⟨w,rfl⟩
  · rw [fill_eq h, fill_eq h]
    refine (dist_wCenter_le _ _).trans ?_
    calc
      _ ≤ ∫ _ : Circle, dist u v ∂circleMeasure :=
        integral_mono (loop_integrable (by fun_prop)) (integrable_const _)
          (fun t => ContinuousMap.dist_apply_le_dist (discMove.circle z h t))
      _ = _ := by simp
  · simpa using ContinuousMap.dist_apply_le_dist (f := u) (g := v) w

private theorem continuousOn_sphere (u : C(Circle, X)) :
    ContinuousOn (fill u) (sphere (0:ℂ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun z : Circle => fill u z)
  simp_rw [fill_circle]
  exact u.continuous

private theorem cont_dist {α β : Type*} [TopologicalSpace α] [MetricSpace β]
    {s : Set α} {f g : α → β} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun z => dist (f z) (g z)) s :=
  fun x hx => Tendsto.dist (hf x hx) (hg x hx)

private theorem dist_fill_poisson {z : ℂ} (hz : z ∈ D) (u : C(Circle, X)) (x : X) :
    dist (fill u z) x ≤ poisson (fun a => dist (fill u a) x) 0 1 z := by
  rcases disk_cases hz with h|⟨w,rfl⟩
  · rw [poisson_eq_move_avg h (cont_dist (continuousOn_sphere u) continuousOn_const),
        avg_eq_integral_one, fill_eq h]
    refine (wCenter_dist_le _ _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change dist (u (discMove.circle z h t)) x =
      dist (fill u (discMove.circle z h t)) x
    rw [fill_circle]
  · rw [poisson.of_sphere (show (w:ℂ) ∈ sphere 0 1 from w.property)]

theorem continuousOn_fill (u : C(Circle, X)) : ContinuousOn (fill u) D := by
  have hB : ContinuousOn (fill u) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_wCenter.comp
      ((continuous_const (y:=u)).compCM discMove.continuous_circle)).congr ?_
    intro z
    exact (fill_eq z.2 u).symm
  intro z hz
  rcases disk_cases hz with h|⟨w,rfl⟩
  · exact ((hB z h).continuousAt (isOpen_ball.mem_nhds h)).continuousWithinAt
  · refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
      (mem_of_superset self_mem_nhdsWithin (fun z hz => dist_fill_poisson hz u _)) ?_
    have hp := poisson.continuousOn
      (cont_dist (continuousOn_sphere u) (continuousOn_const (c := fill u w))) _ hz
    rw [ContinuousWithinAt, poisson.of_sphere (show (w:ℂ) ∈ sphere 0 1 from w.property)] at hp
    simpa using hp

namespace WHolo

variable {s t : Set ℂ} {f g : ℂ → X}

private theorem circle_mem (z : Circle) : (z:ℂ) ∈ D :=
  sphere_subset_closedBall z.property

theorem congr (hf : WHolo f s) (h : Set.EqOn f g s) : WHolo g s where
  continuousOn := hf.continuousOn.congr h.symm
  center φ hφ hs u hu := by
    rw [hf.center φ hφ hs u, h (hs (mem_closedBall_self zero_le_one))]
    exact fun z => (hu z).trans (h (hs (circle_mem z))).symm

theorem mono (hf : WHolo f s) (h : t ⊆ s) : WHolo f t where
  continuousOn := hf.continuousOn.mono h
  center φ hφ hs := hf.center φ hφ (fun _ hz => h (hs hz))

theorem eq_fill (hf : WHolo f D) (u : C(Circle, X)) (hu : ∀ z : Circle, f z = u z) :
    Set.EqOn f (fill u) D := by
  intro z hz
  rcases disk_cases hz with h|⟨w,rfl⟩
  · rw [fill_eq h, hf.center (discMove z) ⟨(discMove.analytic h).continuousOn,
        (discMove.analytic h).differentiableOn.mono ball_subset_closedBall⟩
        (discMove.maps_closedBall h), discMove.at_zero]
    exact fun t => (hu (discMove.circle z h t)).symm
  · rw [fill_circle, hu]

/-- It suffices to test disks analytic on a neighborhood, landing in the interior. -/
theorem of_interior (hf : ContinuousOn f s)
    (h : ∀ φ : ℂ → ℂ, AnalyticOnNhd ℂ φ D → Set.MapsTo φ D (interior s) →
      ∀ u : C(Circle, X), (∀ z : Circle, u z = f (φ z)) → wCenter u = f (φ 0)) :
    WHolo f s where
  continuousOn := hf
  center φ hφ hs u hu := by
    have ha := hφ.2.analyticOnNhd isOpen_ball
    let scale (r : I) (z : ℂ) := ((r:ℝ):ℂ)*z
    have hh (r : I) (z : ℂ) (hz : z ∈ D) : ‖scale r z‖ ≤ (r:ℝ) := by
      rw [mem_closedBall, dist_zero_right] at hz
      unfold scale
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg r)]
      exact mul_le_of_le_one_right (unitInterval.nonneg r) hz
    let loops : C(I × Circle, X) :=
      ⟨_, (hf.comp hφ.1 hs).comp_continuous
        (show Continuous (fun p : I × Circle => scale p.1 p.2) by unfold scale; fun_prop)
        (fun p => by
          rw [mem_closedBall, dist_zero_right]
          exact (hh p.1 _ (circle_mem _)).trans (unitInterval.le_one _))⟩
    have hu1 : loops.curry 1 = u := by
      ext z
      rw [hu]
      change f (φ (scale 1 z)) = _
      simp [scale]
    rw [← hu1]
    have h1 : (1 : I) ∈ closure (Set.Ico 0 1) := by
      rw [closure_Ico (by simp)]
      simp
    refine closure_minimal ?_ (isClosed_eq
      (continuous_wCenter.comp loops.curry.continuous) continuous_const) h1
    intro r hr
    change wCenter (loops.curry r) = f (φ 0)
    have hrs : Set.MapsTo (scale r) D B := by
      intro z hz
      rw [mem_ball, dist_zero_right]
      exact (hh r z hz).trans_lt hr.2
    rcases ha.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩|ho
    · have hw' : loops.curry r = .const _ (f w) := by
        ext z
        exact congrArg f (hw _ (hrs (circle_mem _)))
      rw [hw', wCenter_const, hw _ (mem_ball_self one_pos)]
    · have hm : φ '' B ⊆ interior s :=
        interior_maximal (by rintro _ ⟨_,hz,rfl⟩; exact hs (ball_subset_closedBall hz))
          (ho _ Set.Subset.rfl isOpen_ball)
      have hf' := h _ (ha.comp (by unfold scale; exact analyticOnNhd_const.mul analyticOnNhd_id)
        hrs) (fun _ hz => hm ⟨_,hrs hz,rfl⟩) (loops.curry r) (fun _ => rfl)
      simpa [scale] using hf'

theorem comp (hf : WHolo f s) {g : ℂ → ℂ} (hc : ContinuousOn g t)
    (hd : DifferentiableOn ℂ g (interior t)) (hm : Set.MapsTo g t s) :
    WHolo (f ∘ g) t := by
  refine of_interior (hf.continuousOn.comp hc hm) ?_
  intro φ hφ hs u hu
  exact hf.center (g ∘ φ) ⟨hc.comp hφ.continuousOn (hs.mono_right interior_subset),
    (hd.comp hφ.differentiableOn hs).mono ball_subset_closedBall⟩
    (hm.comp (hs.mono_right interior_subset)) u hu

theorem const (x : X) (s : Set ℂ) : WHolo (fun _ => x) s where
  continuousOn := continuousOn_const
  center _ _ _ u hu := by
    rw [show u = .const _ x from ContinuousMap.ext hu, wCenter_const]

private def loop {h : ℂ → X} (hc : ContinuousOn h D) : C(Circle, X) :=
  ⟨_,hc.comp_continuous (show Continuous (fun z : Circle => (z:ℂ)) from continuous_subtype_val)
    circle_mem⟩

theorem map {g : X → Y} (hf : WHolo f s) (hg : WMap g) :
    WHolo (g ∘ f) s where
  continuousOn := hg.continuous.comp_continuousOn hf.continuousOn
  center φ hφ hs v hv := by
    let u := loop (hf.continuousOn.comp hφ.1 hs)
    have h := hf.center φ hφ hs u (fun _ => rfl)
    rw [Function.comp_apply, ← h]
    exact (hg.map u v (fun z => (hv z).symm)).symm

theorem map₂ {g : ℂ → Y} {p : X → Y → Z} (hf : WHolo f s)
    (hg : WHolo g s) (hp : WMap₂ p) :
    WHolo (fun z => p (f z) (g z)) s where
  continuousOn := hp.continuous.comp_continuousOn (hf.continuousOn.prodMk hg.continuousOn)
  center φ hφ hs w hw := by
    let u := loop (hf.continuousOn.comp hφ.1 hs)
    let v := loop (hg.continuousOn.comp hφ.1 hs)
    rw [← hf.center φ hφ hs u (fun _ => rfl), ← hg.center φ hφ hs v (fun _ => rfl)]
    exact (hp.map u v w (fun z => (hw z).symm)).symm

theorem psh₂ {g : ℂ → Y} {P : X → Y → ℝ} (hf : WHolo f s)
    (hg : WHolo g s) (hc : Continuous (Function.uncurry P))
    (h : ∀ (u : C(Circle,X)) (v : C(Circle,Y)),
      P (wCenter u) (wCenter v) ≤ ∫ z, P (u z) (v z) ∂circleMeasure) :
    Subharmonic (fun z => P (f z) (g z)) s := by
  refine Subharmonic.of_le (hc.comp_continuousOn (hf.continuousOn.prodMk hg.continuousOn)) ?_
  intro a r hr ha
  let φ (z : ℂ) := a + (r:ℂ)*z
  have hm : Set.MapsTo φ D s := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    apply ha
    unfold φ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left,
       norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz
  have hφ : ContinuousOn φ D ∧ DifferentiableOn ℂ φ B := by
    constructor <;> unfold φ <;> fun_prop
  let u := loop (hf.continuousOn.comp hφ.1 hm)
  let v := loop (hg.continuousOn.comp hφ.1 hm)
  specialize h u v
  rw [hf.center φ hφ hm u (fun _ => rfl), hg.center φ hφ hm v (fun _ => rfl),
      show φ 0 = a by simp [φ]] at h
  rw [avg_eq_integral]
  exact h

theorem psh {P : X → ℝ} (hf : WHolo f s) (hc : Continuous P)
    (h : ∀ u : C(Circle,X), P (wCenter u) ≤ ∫ z, P (u z) ∂circleMeasure) :
    Subharmonic (fun z => P (f z)) s :=
  hf.psh₂ (P := fun x _ => P x) hf (hc.comp continuous_fst) (fun u _ => h u)

theorem psh_dist (hf : WHolo f s) (hg : WHolo g s) :
    Subharmonic (fun z => dist (f z) (g z)) s :=
  hf.psh₂ hg continuous_dist dist_wCenter_le

end WHolo

theorem DiskSpace.iff :
    DiskSpace X ↔ ∀ u : C(Circle,X), WHolo (fill u) D := by
  constructor
  · intro h u
    obtain ⟨f,hf,h⟩ := DiskSpace.extend u
    exact hf.congr (hf.eq_fill u h)
  · exact fun h => ⟨fun u => ⟨_, h u, fill_circle _⟩⟩

theorem wholo_fill [DiskSpace X] (u : C(Circle,X)) : WHolo (fill u) D :=
  DiskSpace.iff.mp inferInstance u

theorem WMap.fill_map {f : X → Y} (hf : WMap f) (u : C(Circle,X)) (v : C(Circle,Y))
    (h : ∀ z, f (u z) = v z) {z : ℂ} (hz : z ∈ D) :
    f (fill u z) = fill v z := by
  rcases disk_cases hz with h'|⟨w,rfl⟩
  · rw [fill_eq h', fill_eq h']
    exact hf.map _ _ (fun _ => h _)
  · rw [fill_circle, fill_circle, h]

theorem WMap.disk [DiskSpace Y] {f : X → Y} (hf : WMap f) (hi : Function.Injective f) :
    DiskSpace X := by
  refine DiskSpace.iff.mpr fun u => ⟨continuousOn_fill _, ?_⟩
  intro φ hφ hs w hw
  let post (p : C(Circle,X)) : C(Circle,Y) := ⟨_, hf.continuous.comp p.continuous⟩
  have hd (z) (hz : z ∈ D) := hf.fill_map u (post u) (fun _ => rfl) (hs hz)
  apply hi
  rw [hd _ (mem_closedBall_self zero_le_one), hf.map w (post w) (fun _ => rfl)]
  refine (wholo_fill (post u)).center φ hφ hs (post w) ?_
  intro z
  exact (congrArg f (hw z)).trans (hd z (sphere_subset_closedBall z.property))

theorem WHolo.of_locally [DiskSpace X] {s : Set ℂ} {f : ℂ → X} (hc : ContinuousOn f s)
    (h : ∀ z ∈ interior s, ∃ t ∈ 𝓝 z, WHolo f t) : WHolo f s := by
  refine of_interior hc ?_
  intro φ hφ hs u hu
  have hp : Subharmonic (fun z => dist (fill u z) ((f ∘ φ) z)) D := by
    apply Subharmonic.of_locally (cont_dist (continuousOn_fill u)
      (hc.comp hφ.continuousOn (hs.mono_right interior_subset)))
    intro z hz
    obtain ⟨t,ht,hf⟩ := h _ (hs (interior_subset hz))
    have hn := mem_interior_iff_mem_nhds.mp hz
    refine ⟨D ∩ φ ⁻¹' t, inter_mem hn ((hφ _ (interior_subset hz)).continuousAt ht),
      ((wholo_fill u).mono Set.inter_subset_left).psh_dist ?_⟩
    exact hf.comp (hφ.continuousOn.mono Set.inter_subset_left)
      (hφ.differentiableOn.mono (interior_subset.trans Set.inter_subset_left)) (fun _ h => h.2)
  rw [← fill_zero]
  refine dist_le_zero.mp (hp.le_const_closedBall one_pos ?_ _ (mem_closedBall_self zero_le_one))
  intro z hz
  exact dist_le_zero.mpr ((fill_circle u ⟨z,hz⟩).trans (hu ⟨z,hz⟩))

theorem WHolo.uniform_lim {s : Set ℂ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → X} {f : ℂ → X} (h : TendstoUniformlyOn F f l s)
    (hF : ∀ᶠ i in l, WHolo (F i) s) : WHolo f s where
  continuousOn := h.continuousOn (hF.mono (fun _ hi => hi.continuousOn)).frequently
  center φ hφ hs u hu := by
    refine dist_le_zero.mp (le_of_forall_gt_imp_ge_of_dense fun ε he => ?_)
    obtain ⟨i,hi,hε⟩ := (hF.and (tendstoUniformlyOn_iff.mp h (ε/2) (by positivity))).exists
    let v := loop (hi.continuousOn.comp hφ.1 hs)
    have hdist : dist u v ≤ ε/2 := by
      refine (ContinuousMap.dist_le (by positivity)).mpr fun z => ?_
      rw [hu]
      exact (hε _ (hs (circle_mem z))).le
    refine (dist_triangle _ (wCenter v) _).trans ?_
    have h₁ : dist (wCenter u) (wCenter v) ≤ dist u v := by
      simpa using lipschitz_wCenter.dist_le_mul u v
    have h₂ : dist (wCenter v) (f (φ 0)) ≤ ε/2 := by
      rw [hi.center φ hφ hs v (fun _ => rfl), dist_comm]
      exact (hε _ (hs (mem_closedBall_self zero_le_one))).le
    linarith

theorem tendsto_fill {ι : Type*} {l : Filter ι}
    {v : ι → C(Circle,X)} {u : C(Circle,X)} (h : Tendsto v l (𝓝 u)) :
    TendstoUniformlyOn (fun i => fill (v i)) (fill u) l D := by
  refine tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp h ε he] with i hi z hz
  exact (dist_fill_le hz u (v i)).trans_lt (by rwa [dist_comm])

theorem isClosed_wholo_fill : IsClosed {u : C(Circle,X) | WHolo (fill u) D} := by
  apply isClosed_of_closure_subset
  intro u hu
  obtain ⟨v,hv,h⟩ := mem_closure_iff_seq_limit.mp hu
  exact WHolo.uniform_lim (tendsto_fill h) (Eventually.of_forall hv)

theorem WClosed.disk [DiskSpace X] {s : Set X} (h : WClosed s) :
    letI := h.space
    DiskSpace s :=
  letI := h.space
  h.wMap_val.disk Subtype.val_injective
