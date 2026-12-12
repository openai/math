module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatComparisonPrinciple
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDistributionalComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalVariationalTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatIsometricTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalSemicontinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Comparison proof
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u
variable [Keel]

section
variable {k : Kind} (c : Tile k.Plane)

lemma weight_cont {s} (hs : s ⊆ c.source) {w} (hw : EqOn w (weight c) s) :
    ContinuousOn w s ∧ ∀ z ∈ s, 0 < w z := by
  obtain ⟨g,hg⟩ := Keel.plane_gown k
  have he z (hz : z ∈ s) : w z = g.stretch c z ^ 2 := by
    rw [hw hz, Keel.stretch hg c (hs hz)]
    rfl
  exact ⟨(((g.smooth c).continuousOn.pow 2).mono hs).congr he,
    fun z hz => by rw [he z hz]; exact pow_pos (g.pos c (hs hz)) _⟩

lemma weight_sq {h} (hh : Fits k id h) {z} (hz : z ∈ c.source) :
    weight c z = h.stretch c z ^ 2 := by
  rw [Keel.stretch hh c hz]
  rfl

lemma weight_sheet {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {p : k.Plane → S} {g} (hp : Hol p) (hg : Fits k p g)
    {s} (ho : IsOpen s) (hc : s ⊆ c.source)
    (d : Tile S) (hd : s ⊆ d.source) (he : EqOn (p ∘ c) d s) :
    EqOn (fun z => g.stretch d z ^ 2) (weight c) s := by
  obtain ⟨h,hh⟩ := Keel.plane_gown k
  intro z hz
  rw [weight_sq c hh (hc hz), (ConformalMetric.pull_iff hp).mp (Keel.pull hg hh) c _ (hc hz),
    g.speed_congr (he.eventuallyEq_of_mem (ho.mem_nhds hz)), g.speed_stretch d (hd hz)]

lemma shift_sheet (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) :
    ∃ d : Tile k.Plane, d.source = c.source ∧ ⇑d = a ∘ c ∧ EqOn (weight c) (weight d) c.source := by
  let d := Tile.ofInjOn (a ∘ c) c.source c.open_source
    (fun _ hz _ hw h => c.injOn hz hw (a.injective h)) (fun z hz => (ha _).comp z (c.hol hz))
  obtain ⟨g,hg⟩ := Keel.plane_gown k
  refine ⟨d,rfl,rfl,fun z hz => ?_⟩
  rw [weight_sq c hg hz, weight_sq d hg hz,
    (ConformalMetric.pull_iff ha).mp (Keel.isom_pull hg ha a.isometry) c z hz, ← g.speed_stretch d hz]
  rfl
end

omit [Keel] in
lemma warm_sheet
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
    [IsSurface S] [BorelSpace S]
    {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [DiskSpace X] [PureSpace X]
    {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
    ⦃f : k.Plane → X⦄ (hf : Test g B ρ f) ⦃F⦄ (hF : HeatPath g B ρ f F)
    {s} {w} (c : Tile k.Plane) (hc : s ⊆ c.source) (hw : EqOn w (weight c) s) :
    Warm s w (fun t z => F t (c z)) := by
  have hb : WMap (IsometryEquiv.refl X) :=
    ⟨continuous_id, fun _ _ h => congrArg wCenter (ContinuousMap.ext h)⟩
  exact Warm.lift _ hb hr hf hF c hc hw

variable [Hull] [FieldRecovery.PairedData.{u}] [Variational.{u}] [Relaxation.{u}] [LocalLSC.{u}]
  [Harbor] [Dry.{u}] [Window.{u}] [Ink.{u}] [MeshCosts.Wash.{u}] [MeshCosts.DilationBounds.{u,u}]

section
variable
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  {s : Set ℂ} {w : ℂ → ℝ} {F G : ℝ → ℂ → X}

lemma Warm.ignites (hs : IsOpen s) (hf : Warm s w F) :
    ContinuousOn w s ∧ (∀ z ∈ s, 0 < w z) ∧ ∀ z ∈ s, ∃ V ∈ 𝓝 z, ∀ U K,
      U ⊆ V → Mat U K → Kindle U K w F := by
  cases hf with
  | lift b hb hr hf hF c hc hw =>
    have hp := hr.coast
    refine ⟨(weight_cont c hc hw).1, (weight_cont c hc hw).2, fun z hz => ?_⟩
    obtain ⟨d,hd,hz',hs'⟩ := c.exists_post hp.hol hp.reg.cover.isLocalHomeomorph (hc hz)
    refine ⟨_, inter_mem (hs.mem_nhds hz) (d.open_source.mem_nhds hz'), fun U K hu hm => ?_⟩
    have hsu := hu.trans inter_subset_left
    have hdu := hu.trans inter_subset_right
    rename_i f F
    have := Nonempty.intro (f (c z))
    exact (hF.kindle hr hf (ease hr.valid.toLocal) ⟨c,d,hs',hd⟩ hm hdu
      ((hw.mono hsu).trans (weight_sheet c hp.hol hr.fits hm.op
        (hsu.trans hc) d hdu (fun _ _ => congrFun hd.symm _)).symm)).post b hb
  | stationary hf hl hw hp hb =>
    exact ⟨hw,hp,fun _ hz => ⟨_,hs.mem_nhds hz,fun _ _ hu hm =>
      eulerApproximation_stationary hm (fun _ h => hp _ (hu (hm.sub h))) (hf.mono hu) (hl.mono hu) hb⟩⟩

lemma comparison [WeakCalculus.Scalar] [Rope.{u}] [Glass]
    (hs : IsOpen s) (hf : Warm s w F) (hg : Warm s w G) :
    Subcaloric s w (fun t => apart (F t) (G t)) := by
  obtain ⟨hw,hp,hf⟩ := hf.ignites hs
  refine quench hw fun K hk hc => WeakStepBounds.glue hc (hw.mono hk) (fun z hz => ?_)
  obtain ⟨V,hv,hf⟩ := hf z (hk hz)
  obtain ⟨W,hw',hg⟩ := (hg.ignites hs).2.2 z (hk hz)
  obtain ⟨U,hu,ho,hz⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hv (inter_mem hw' (hs.mem_nhds (hk hz))))
  obtain ⟨L,hl,hz,hlu⟩ := exists_compact_subset ho hz
  have hm : Mat U L := ⟨ho,hl,hlu⟩
  have hLS : L ⊆ s := fun _ x => (hu (hlu x)).2.2
  exact ⟨L,mem_interior_iff_mem_nhds.mp hz,hl,(hf U L (fun _ x => (hu x).1) hm).pair
    Glass.pulse hm (hw.mono hLS) (fun _ hx => hp _ (hLS hx))
      (hg U L (fun _ x => (hu x).2.1) hm)⟩
end

theorem Comparison.of_prerequisites [WeakCalculus.Scalar] [Rope.{u}] [Glass] : Comparison.{u} where
  div_grad w x hw f hf := by
    have h (v) : (fun y => w y * (fderiv ℝ f y v / w y)) =ᶠ[𝓝 x] EmbeddingLaw.part v f :=
      hw.mono fun y hy => mul_div_cancel₀ _ hy.ne'
    rw [(h 1).fderiv_eq, (h Complex.I).fderiv_eq]
    exact EmbeddingLaw.lap hf
  compare := fun hs _ _ _ hf hg => comparison hs hf hg
  cont_pos := weight_cont
  warm := warm_sheet
  sheet := by
    intro S _ _ _ k p g hp hg d x r hr hs s
    refine ⟨fun y hy => ?_, fun c hc he => weight_sheet c hp.hol hg isOpen_ball hc d hs he⟩
    let c := d.sub s isOpen_ball hs
    have : ContractibleSpace c.source :=
      (convex_ball x r).contractibleSpace ⟨x,mem_ball_self hr⟩
    obtain ⟨a,ha,hx,he⟩ := Hull.lift_tile hp.hol c
      (hp.cover.isCoveringMapOn.mono (subset_univ _)) inferInstance (mem_ball_self hr) hy
    exact ⟨a,hx,ha.ge,he⟩
  translate := by
    intro S _ _ _ _ _ k p g X _ _ _ _ _ _ B ρ hr f hf F hF a ha c
    obtain ⟨d,hd,he,hw⟩ := shift_sheet c a ha
    change Subcaloric _ _ (fun t => apart (F t ∘ c) (F t ∘ a ∘ c))
    rw [←he]
    exact comparison c.open_source (warm_sheet hr hf hF c .rfl (eqOn_refl ..))
      (warm_sheet hr hf hF d hd.ge hw)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
