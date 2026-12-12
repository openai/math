module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts

/-!
# Length stretch on a holomorphic disk and pulling back gowns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

namespace ConformalMetric

variable {S T U : Type}
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  [TopologicalSpace U] [ChartedSpace ℂ U]

variable (g : ConformalMetric S) {f : ℂ → S} {z : ℂ}

/-- The stretch on a holomorphic disk (at z). -/
def speed (f : ℂ → S) (z : ℂ) : ℝ :=
  let c := Tile.here (f z)
  g.stretch c (c.symm (f z)) * ‖deriv (c.symm ∘ f) z‖

theorem speed_congr {f' : ℂ → S} (h : f =ᶠ[𝓝 z] f') :
    g.speed f z = g.speed f' z := by
  unfold speed
  rw [h.self_of_nhds]
  simp only [(h.fun_comp (Tile.here (f' z)).symm).deriv_eq]

theorem speed_nonneg (f : ℂ → S) (z : ℂ) : 0 ≤ g.speed f z :=
  mul_nonneg (g.pos _ ((Tile.here (f z)).map_target (Tile.mem_here _))).le (norm_nonneg _)

theorem speed_stretch (c : Tile S) (hz : z ∈ c.source) :
    g.speed c z = g.stretch c z :=
  (g.compat c _ hz (Tile.mem_here _)).symm

theorem speed_comp {k : ℂ → ℂ} (hf : HolAt f (k z)) (hk : DifferentiableAt ℂ k z) :
    g.speed (f ∘ k) z = g.speed f (k z) * ‖deriv k z‖ := by
  have ha := holAt_iff_analyticAt.mp
    (((Tile.here _).hol_symm (Tile.mem_here (f (k z)))).comp _ hf)
  simp only [speed, Function.comp_apply]
  rw [← Function.comp_assoc, deriv_comp _ ha.differentiableAt hk, norm_mul, mul_assoc]

theorem speed_eq (hf : HolAt f z) (c : Tile S) (hz : f z ∈ c.target) :
    g.speed f z = g.stretch c (c.symm (f z)) * ‖deriv (c.symm ∘ f) z‖ := by
  have ha := holAt_iff_analyticAt.mp ((c.hol_symm hz).comp _ hf)
  have ht : (c.symm ∘ f) z ∈ c.source := c.map_target hz
  have e : c ∘ c.symm ∘ f =ᶠ[𝓝 z] f :=
    hf.continuousAt.eventually (c.eventually_right_inverse hz)
  rw [← g.speed_congr e, g.speed_comp (c.hol ht) ha.differentiableAt, g.speed_stretch c ht]
  rfl

variable {g} {h : ConformalMetric T} {p : T → S}

omit [IsSurface T] in
theorem pull_iff (hp : Hol p) :
    h.Pull g p ↔ ∀ (c : Tile T) (z : ℂ), z ∈ c.source →
      h.stretch c z = g.speed (p ∘ c) z := by
  constructor
  · exact fun h c z hz => h c _ hz (Tile.mem_here _)
  · intro a c d z hz hd
    exact (a c z hz).trans (g.speed_eq ((hp _).comp _ (c.hol hz)) d hd)

theorem Pull.speed (a : h.Pull g p) (hp : Hol p)
    {f : ℂ → T} (hf : HolAt f z) :
    h.speed f z = g.speed (p ∘ f) z := by
  obtain ⟨c,hc⟩ : ∃ c : Tile T, f z ∈ c.target := ⟨_, Tile.mem_here _⟩
  have e : c ∘ c.symm ∘ f =ᶠ[𝓝 z] f := hf.continuousAt.eventually (c.eventually_right_inverse hc)
  have ha := holAt_iff_analyticAt.mp ((c.hol_symm hc).comp _ hf)
  rw [h.speed_eq hf c hc, (pull_iff hp).mp a c _ (c.map_target hc)]
  rw [← g.speed_congr (e.fun_comp p), ← Function.comp_assoc p c,
    g.speed_comp (show HolAt (p ∘ c) ((c.symm ∘ f) z) from
      (hp _).comp _ (c.hol (c.map_target hc))) ha.differentiableAt]
  rfl

theorem Pull.comp {q : U → T} {g' : ConformalMetric U}
    (a : h.Pull g p) (b : g'.Pull h q) (hp : Hol p) (hq : Hol q) :
    g'.Pull g (p ∘ q) := by
  refine (pull_iff (hp.comp hq)).mpr fun c z hz => ?_
  exact ((pull_iff hq).mp b c z hz).trans (a.speed hp ((hq _).comp _ (c.hol hz)))

omit [IsSurface T]

theorem _root_.OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Tile.exists_post
    (c : Tile T) (hp : Hol p) (he : IsLocalHomeomorph p)
    {z : ℂ} (hz : z ∈ c.source) :
    ∃ d : Tile S, ⇑d = p ∘ c ∧ z ∈ d.source ∧ d.source ⊆ c.source := by
  obtain ⟨e,hce,rfl⟩ := he (c z)
  exact ⟨Tile.ofHol (c.trans e) (fun w hw => (hp _).comp _ (c.hol hw.1)),
    rfl, ⟨hz,hce⟩, inter_subset_left⟩

variable (g p)

def pullback (hp : Hol p) (he : IsLocalHomeomorph p) : ConformalMetric T where
  stretch c := g.speed (p ∘ c)
  pos c z hz := by
    obtain ⟨d,hd,hz',-⟩ := c.exists_post hp he hz
    rw [← hd, speed_stretch g d hz']
    exact g.pos d hz'
  smooth c z hz := by
    obtain ⟨d,hd,hz',-⟩ := c.exists_post hp he hz
    rw [← hd]
    exact (((g.smooth d).contDiffAt (d.open_source.mem_nhds hz')).congr_of_eventuallyEq
      ((d.open_source.eventually_mem hz').mono fun _ hw => g.speed_stretch d hw)).contDiffWithinAt
  compat c d z hz hz' := by
    have e : (p ∘ d) ∘ d.symm ∘ c =ᶠ[𝓝 z] p ∘ c :=
      ((c.continuousAt hz).eventually (d.eventually_right_inverse hz')).mono
        fun _ hh => congrArg p hh
    exact (speed_congr g e).symm.trans
      (speed_comp g (by exact (hp _).comp _ (d.hol (d.map_target hz')))
        (c.analytic_change d hz hz').differentiableAt)

theorem pullback_pull (hp : Hol p) (he : IsLocalHomeomorph p) :
    (g.pullback p hp he).Pull g p :=
  (pull_iff hp).mpr fun _ _ _ => rfl

theorem pullback_stretch (hp : Hol p) (he : IsLocalHomeomorph p)
    (c : Tile T) :
    (g.pullback p hp he).stretch c = g.speed (p ∘ c) := rfl

end ConformalMetric

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
