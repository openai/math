module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskStretch
import Mathlib.Analysis.Normed.Module.Connected
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PlaneMetric
import all OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet.Disk

-- Substantial private covering translation of Curves uniformization.

/-!
# Schwarz and disk extremality; uniformization examples

Uses Curves and PeriodRelations orbit jets.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompactificationBoundary

open Topology Set Metric Filter
open scoped UpperHalfPlane

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  {p : ℍ → S} {g : ConformalMetric S}

lemma planeSlope {h : ConformalMetric ℍ} (hh : Fits (S := ℍ) .hyp id h)
    {f : ℂ → ℍ} {z} (hf : HolAt f z) :
    Tendsto (fun w => dist (f w) (f z) / dist w z) (𝓝[≠] z) (𝓝 (h.speed f z)) := by
  have e : h.speed f z = _ := QuotientMetricDescent.speed hh hf
  rw [e]
  exact QuotientMetricDescent.tendsto_rate (k := .hyp) hf

lemma centered {h : ConformalMetric ℍ} (hh : Fits (S := ℍ) .hyp id h) (x : ℍ) :
    ∃ c : Tile ℍ, c.source = ball 0 1 ∧ c.target = univ ∧ c 0 = x ∧
      h.speed c 0 = 2 ∧ ∀ z ∈ c.source, Real.tanh (dist (c z) x / 2) = ‖z‖ := by
  obtain ⟨c, cs, ct, m⟩ := Axis.centered x
  have ez : c.symm x = 0 := by simpa using m x
  have cz : c 0 = x := ez ▸ c.right_inv (ct.symm ▸ mem_univ _)
  have z : 0 ∈ c.source := cs.symm ▸ mem_ball_self zero_lt_one
  have d (w : ℂ) (hw : w ∈ c.source) : Real.tanh (dist (c w) x / 2) = ‖w‖ := by
    rw [← m, c.left_inv hw]
  refine ⟨c, cs, ct, cz, ?_, d⟩
  have ht : HasDerivAt Real.tanh 1 0 := by
    rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    simpa using! (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (by simp)
  have g : Tendsto (dslope Real.tanh 0) (𝓝 0) (𝓝 1) := by
    simpa [ContinuousAt, ht.deriv] using continuousAt_dslope_same.mpr ht.differentiableAt
  have u : Tendsto (fun w => dist (c w) (c 0) / 2) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa using (((c.continuousAt z).dist (tendsto_const_nhds (x := c 0))).div_const 2)
  have t := (planeSlope hh (c.hol z)).mul ((g.comp u).mono_left nhdsWithin_le_nhds)
  rw [mul_one] at t
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (c.open_source.mem_nhds z)] with w hw hcw
  simp only [Function.comp_apply, cz, dist_zero_right]
  have e := sub_smul_dslope Real.tanh 0 (dist (c w) x / 2)
  rw [sub_zero, smul_eq_mul, Real.tanh_zero, sub_zero, d w hcw] at e
  rw [div_mul_eq_mul_div, eq_div_iff (norm_ne_zero_iff.mpr hw)]
  linarith only [e]

variable [Hull] [Keel]

omit [Keel] in
lemma plane_lift (hp : Model .hyp p) {f : ℍ → S} (hf : Hol f) :
    ∃ φ : ℍ → ℍ, Hol φ ∧ p ∘ φ = f := by
  have : SimplyConnectedSpace ℍ := Hull.simply_plane .hyp
  obtain ⟨x, hx⟩ := hp.surj (f UpperHalfPlane.I)
  obtain ⟨φ, hφ, -, e⟩ := Hull.lift hp.hol hp.cover hf hx
  exact ⟨φ, hφ, e⟩

public lemma plane_contract (hp : Model .hyp p) (hg : Fits .hyp p g)
    {f : ℍ → S} (hf : Hol f) (x y : ℍ) :
    g.d (f x) (f y) ≤ dist x y := by
  obtain ⟨φ, hφ, rfl⟩ := plane_lift hp hf
  exact ((Keel.mile hp hg).d_le _ _).trans (Axis.nonexp hφ x y)

public lemma plane_speed (hp : Model .hyp p) (hg : Fits .hyp p g)
    {h : ConformalMetric ℍ} (hh : Fits (S := ℍ) .hyp id h)
    {f : ℍ → S} (hf : Hol f) {a : ℂ → ℍ} {z} (ha : HolAt a z) :
    g.speed (f ∘ a) z ≤ h.speed a z := by
  obtain ⟨φ, hφ, rfl⟩ := plane_lift hp hf
  have hb := (hφ _).comp _ ha
  have pull : h.Pull g p := Keel.pull hg hh
  rw [Function.comp_assoc, ← pull.speed hp.hol hb]
  exact le_of_tendsto_of_tendsto' (planeSlope hh hb) (planeSlope hh ha) fun _ =>
    div_le_div_of_nonneg_right (Axis.nonexp hφ _ _) dist_nonneg

omit [Hull] in
public theorem plane_ready : Model (S := ℍ) .hyp id ∧ ∃ h, Fits (S := ℍ) .hyp id h := by
  have c : IsCoveringMap (id : ℍ → ℍ) :=
    isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
        (show IsClosedMap (id : ℍ → ℍ) from (Homeomorph.refl ℍ).isClosedMap)
        (fun x _ => finite_singleton x) (fun x _ => (Homeomorph.refl ℍ).isLocalHomeomorph x))
  exact ⟨⟨contMDiff_id, c, Function.surjective_id⟩, Keel.plane_gown .hyp⟩

public theorem unit_speed (hp : Model .hyp p) (hg : Fits .hyp p g)
    {f : ℂ → S} (hf : ∀ z ∈ ball 0 1, HolAt f z) :
    g.speed f 0 ≤ 2 := by
  obtain ⟨h, hh⟩ := plane_ready.2
  obtain ⟨c, cs, ct, -, hs, -⟩ := centered hh UpperHalfPlane.I
  have ct' (x) : x ∈ c.target := ct.symm ▸ mem_univ x
  have hf' : Hol (f ∘ c.symm) :=
    fun x => (hf _ (cs ▸ c.map_target (ct' x))).comp _ (c.hol_symm (ct' x))
  have hz : 0 ∈ c.source := cs.symm ▸ mem_ball_self zero_lt_one
  have e : (f ∘ c.symm) ∘ c =ᶠ[𝓝 0] f :=
    (c.eventually_left_inverse hz).mono fun _ he => congrArg f he
  rw [← g.speed_congr e, ← hs]
  exact plane_speed hp hg hh hf' (c.hol hz)

public theorem speed_le (hp : Model .hyp p) (hg : Fits .hyp p g)
    {f : ℂ → S} {z} {r : ℝ} (hr : 0 < r)
    (hf : ∀ w ∈ ball z r, HolAt f w) :
    g.speed f z ≤ 2 / r := by
  let a (w : ℂ) := w * r + z
  have az : a 0 = z := by simp [a]
  have d (w) : HasDerivAt a (r : ℂ) w := by
    simpa only [one_mul] using (((hasDerivAt_id' w).mul_const (r : ℂ)).add_const z)
  have m (w) (hw : w ∈ ball 0 1) : a w ∈ ball z r := by
    rw [mem_ball_zero_iff] at hw
    unfold a
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_left hr hw
  have b := unit_speed hp hg (f := f ∘ a) fun w hw =>
    (hf _ (m w hw)).comp _ (holAt_iff_analyticAt.mpr (by unfold a; fun_prop))
  rw [g.speed_comp (hf _ (m _ (mem_ball_self zero_lt_one))) (d 0).differentiableAt, az,
    (d 0).deriv, Complex.norm_real, Real.norm_of_nonneg hr.le] at b
  exact (le_div_iff₀ hr).mpr b

public theorem schwarz (hp : Model .hyp p) (hg : Fits .hyp p g)
    (c : Tile S) {z} {r : ℝ} (hr : 0 < r) (h : ball z r ⊆ c.source) :
    g.stretch c z ≤ 2 / r := by
  rw [← g.speed_stretch c (h (mem_ball_self hr))]
  exact speed_le hp hg hr fun _ hw => c.hol (h hw)

public theorem disk (f : ℂ → ℍ) {z} {r : ℝ} (hf : ∀ w ∈ ball z r, HolAt f w) :
    ∀ v ∈ ball z (r/2), ∀ w ∈ ball z (r/2), dist (f v) (f w) ≤ 4 / r * dist v w := by
  obtain ⟨m, g, hg⟩ := plane_ready
  intro v hv w hw
  refine dist_le_of_pointed (convex_ball _ _) (fun x hx C hC => ?_) hv hw
  have pos := dist_nonneg.trans_lt (mem_ball.mp hx)
  have sub : ball x (r/2) ⊆ ball z r :=
    ball_subset_ball' (by linarith only [mem_ball.mp hx])
  have b := speed_le m hg pos (fun y hy => hf y (sub hy))
  rw [show 2 / (r/2) = 4 / r by ring] at b
  have a := planeSlope hg (hf _ (sub (mem_ball_self pos)))
  filter_upwards [eventually_nhdsWithin_iff.mp (a.eventually (gt_mem_nhds (b.trans_lt hC)))]
    with y hy
  rcases eq_or_ne y x with rfl|hne
  · simp
  rw [dist_comm, dist_comm x y]
  exact ((div_lt_iff₀ (dist_pos.mpr hne)).mp (hy hne)).le

omit [Hull] in
public theorem extremal (hp : Model .hyp p) (hg : Fits .hyp p g) (x : S) :
    ∃ f : ℂ → S, (∀ z ∈ ball 0 1, HolAt f z) ∧ f 0 = x ∧ g.speed f 0 = 2 ∧
      ∀ z ∈ ball 0 1, Real.tanh (g.d (f z) x / 2) ≤ ‖z‖ := by
  obtain ⟨h, hh⟩ := plane_ready.2
  obtain ⟨t, rfl⟩ := hp.surj x
  obtain ⟨c, cs, -, ct, hs, he⟩ := centered hh t
  rw [← cs]
  refine ⟨p ∘ c, fun z hz => (hp.hol _).comp _ (c.hol hz), congrArg p ct, ?_, ?_⟩
  · have pull : h.Pull g p := Keel.pull hg hh
    rw [← pull.speed hp.hol (c.hol (cs.symm ▸ mem_ball_self zero_lt_one)), hs]
  · intro z hz
    rw [← he z hz]
    exact Axis.radius_strict.monotone ((Keel.mile hp hg).d_le (c z) t)

open TopologicalSpace

omit [Hull] [Keel] in
public theorem uniform {U : Set ℂ} (ho : IsOpen U) (hn : Uᶜ.Nontrivial)
    (z : ℂ) (hz : z ∈ U) :
    ∃ f : ℂ → ℂ, f 0 = z ∧ DifferentiableOn ℂ f (ball 0 1) ∧
      ∃ hm : MapsTo f (ball 0 1) U, IsCoveringMap hm.restrict := by
  obtain ⟨a, ha, b, hb, h⟩ := hn
  obtain ⟨f, cov⟩ := Curves.Kernel.Disc.exists_cover ho hz ha hb h
  refine ⟨f, cov.base, cov.diff, cov.maps, ?_⟩
  let D := ball (0 : ℂ) 1
  have c : IsCoveringMapOn (D.domRestrict f) U := OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet.Lens.covering cov
  have e : D.domRestrict f ⁻¹' U = univ := eq_univ_of_forall fun x => cov.maps x.property
  -- reverse of IsCoveringMapOn.of_isCoveringMap_subtype
  exact (c.isCoveringMap_restrictPreimage U).comp_homeomorph
    ((Homeomorph.setCongr e).trans (Homeomorph.Set.univ D)).symm

omit [Hull] [Keel] in
public theorem line (U : Opens ℂ) (hU : ((U : Set ℂ)ᶜ).Finite)
    (hn : ((U : Set ℂ)ᶜ).Nontrivial) :
    ∃ p : ℍ → U, Fleet .hyp p := by
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp (by
    rw [← compl_compl (U : Set ℂ)]
    exact hU.countable.isPathConnected_compl_of_one_lt_rank (by
      rw [Complex.rank_real_complex]
      norm_num))
  inhabit ↥U
  obtain ⟨f, -, df, hm, cover⟩ := uniform U.isOpen hn _ (default : U).property
  obtain ⟨c, cs, ct, -⟩ := Axis.centered UpperHalfPlane.I
  let e : ℍ ≃ₜ ball (0 : ℂ) 1 :=
    ((Homeomorph.Set.univ ℍ).symm.trans (Homeomorph.setCongr ct.symm)).trans
      (c.symm.toHomeomorphSourceTarget.trans (Homeomorph.setCongr cs))
  let p : ℍ → U := hm.restrict ∘ e
  have cov : IsCoveringMap p := cover.comp_homeomorph e
  refine ⟨p, ⟨?_, cov, ?_⟩, ⟨Sail.cap U hU⟩, by nofun⟩
  · intro x
    change ℍ at x
    change HolAt p x
    rw [(openTile U).holAt_target cov.continuous.continuousAt (by simp)]
    exact (holAt_iff_analyticAt.mpr (df.analyticOnNhd isOpen_ball _ (e x).property)).comp x
      (c.hol_symm (ct.symm ▸ mem_univ x))
  · intro y
    let x := UpperHalfPlane.I
    let w := cov.monodromy (.mk (PathConnectedSpace.somePath (p x) y)) ⟨x, rfl⟩
    exact ⟨w.val, w.property⟩

public theorem tile_test (hp : Model .hyp p) (hg : Fits .hyp p g)
    (c : Tile S) (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ w ∈ ball 0 r, AnalyticAt ℂ f w)
    (hm : MapsTo f (ball 0 r) c.source) :
    g.stretch c (f 0) * ‖deriv f 0‖ ≤ 2 / r := by
  rw [← g.speed_stretch c (hm (mem_ball_self hr)),
    ← g.speed_comp (c.hol (hm (mem_ball_self hr))) (hf 0 (mem_ball_self hr)).differentiableAt]
  exact speed_le hp hg hr fun w hw =>
    (c.hol (hm hw)).comp w (holAt_iff_analyticAt.mpr (hf w hw))

public theorem two_missing (U : Opens ℂ) {π : ℍ → U} (hp : Model .hyp π) :
    ((U : Set ℂ)ᶜ).Nontrivial := by
  by_contra h
  obtain ⟨a, ha⟩ : ∃ a : ℂ, ∀ z : ℂ, z ∉ U → z = a := by
    by_cases e : ∃ z : ℂ, z ∉ U
    · obtain ⟨a, ha⟩ := e
      exact ⟨a, fun _ hz => not_nontrivial_iff.mp h hz ha⟩
    · exact ⟨0, fun z hz => (e ⟨z, hz⟩).elim⟩
  have : Nonempty U := ⟨π UpperHalfPlane.I⟩
  obtain ⟨g, hg⟩ := Keel.gown hp
  let f (z : ℂ) := Complex.exp z + a
  have m (z) : f z ∈ (openTile U).source := by
    rw [openTile_source]
    by_contra h
    exact Complex.exp_ne_zero z (add_eq_right.mp (ha _ h))
  have s := g.pos _ (m 0)
  have t := tile_test hp hg (openTile U) f (div_pos (show (0:ℝ) < 3 by norm_num) s)
    (fun _ _ => by unfold f; fun_prop) (fun z _ => m z)
  rw [show deriv f 0 = 1 by simp [f], norm_one, mul_one, div_div_eq_mul_div] at t
  linarith only [s, t]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompactificationBoundary
