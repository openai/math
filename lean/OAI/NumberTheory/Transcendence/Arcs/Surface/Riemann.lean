module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.Geometry
public import OAI.NumberTheory.Transcendence.Arcs.Surface.RiemannSpec
public import OAI.NumberTheory.Transcendence.Arcs.Surface.Primitive
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

/-!
# The Riemann surface bridge: periods, profile and isomorphisms
-/

@[expose] public section
noncomputable section

open Topology Filter Set MeasureTheory

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open scoped Manifold
namespace Riemann

/-! ## Local complex analysis -/

section

variable {f : ℂ → ℂ} {x : ℂ} {e : OpenPartialHomeomorph ℂ ℂ}

/-- A local homeomorphism is analytic if postcomposing with a nonconstant
analytic function gives something analytic. -/
lemma analytic_of_comp (hx : x ∈ e.source) (hf : AnalyticAt ℂ f (e x))
    (hn : analyticOrderAt (deriv f) (e x) ≠ ⊤)
    (hc : AnalyticAt ℂ (f ∘ e) x) :
    AnalyticAt ℂ e x := by
  have he := e.continuousAt hx
  have hs := e.open_source.mem_nhds hx
  have hp : Tendsto e (𝓝[≠] x) (𝓝[≠] e x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨he.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with y hy hn
    exact fun h => hn (e.injOn hy hx h)
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ he
  have hn' := hf.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (mt analyticOrderAt_eq_top.mpr hn)
  filter_upwards [hp.eventually hn', mem_nhdsWithin_of_mem_nhds hs,
      hc.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (he.eventually hf.eventually_analyticAt).filter_mono nhdsWithin_le_nhds]
    with y hn hy hc hf
  exact (HasDerivAt.of_comp_left (e.continuousAt hy)
    hf.differentiableAt.hasDerivAt hc.differentiableAt.hasDerivAt hn .rfl).differentiableAt

lemma analytic_symm (hx : x ∈ e.source) (h : AnalyticAt ℂ e x) :
    AnalyticAt ℂ e.symm (e x) := by
  refine analytic_of_comp (e := e.symm) (f := e) (e.map_source hx) ?_ ?_
    (analyticAt_id.congr (EventuallyEq.symm (e.symm.eventually_left_inverse (e.map_source hx))))
  · rwa [e.left_inv hx]
  rw [e.left_inv hx]
  intro hn
  have h1 := h.analyticOrderAt_deriv_add_one.symm
  rw [hn, top_add] at h1
  have he := (analyticOrderAt_eq_top.mp h1).and
    (eventually_mem_set.mpr (e.open_source.mem_nhds hx))
  obtain ⟨y, ⟨h0, hy⟩, hne⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ))).and
    self_mem_nhdsWithin).exists
  exact hne (e.injOn hy hx (sub_eq_zero.mp h0))

lemma deriv_ne (hx : x ∈ e.source) (h : AnalyticAt ℂ e x) : deriv e x ≠ 0 := by
  have he : e.symm ∘ e =ᶠ[𝓝 x] id := e.eventually_left_inverse hx
  have h1 := he.deriv_eq (𝕜 := ℂ)
  rw [deriv_id, deriv_comp _ (analytic_symm hx h).differentiableAt h.differentiableAt] at h1
  exact right_ne_zero_of_mul_eq_one h1

lemma order_pull (hx : x ∈ e.source) (h : AnalyticAt ℂ e x)
    (hf : AnalyticAt ℂ f (e x)) :
    analyticOrderAt ((f ∘ e) * deriv e) x = analyticOrderAt f (e x) := by
  rw [analyticOrderAt_mul (hf.comp h) h.deriv, analyticOrderAt_comp_of_deriv_ne_zero h
    (deriv_ne hx h), analyticOrderAt_eq_zero.mpr (.inr (deriv_ne hx h)), add_zero]

lemma oph (hf : AnalyticAt ℂ f x) (hn : deriv f x ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, x ∈ e.source ∧ ⇑e = f :=
  let h := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hn
  ⟨h.toOpenPartialHomeomorph f, h.mem_toOpenPartialHomeomorph_source, rfl⟩

lemma root (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) {k : ℕ} (hk : 0 < k) :
    ∃ g, AnalyticAt ℂ g x ∧ g x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, g y ^ k = f y := by
  have kn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  let z := f x ^ ((k : ℂ)⁻¹)
  have hz : z ^ k = f x := by
    rw [show z = _ from rfl, ← Complex.cpow_mul_nat, inv_mul_cancel₀ kn, Complex.cpow_one]
  have zn : z ≠ 0 := fun h => hn (by rw [← hz, h, zero_pow hk.ne'])
  have ha : AnalyticAt ℂ (· ^ k) z := analyticAt_id.pow _
  obtain ⟨e, he, eq⟩ := oph ha (by simpa using mul_ne_zero kn (pow_ne_zero (k - 1) zn))
  have h : e z = f x := by simpa only [eq]
  refine ⟨e.symm ∘ f, AnalyticAt.comp ?_ hf, ?_, ?_⟩
  · rw [← h]
    exact analytic_symm he (eq.symm ▸ ha)
  · simpa only [Function.comp_apply, ← h, e.left_inv he]
  · filter_upwards [hf.continuousAt.eventually (h ▸ e.symm.eventually_left_inverse
      (e.map_source he))] with y hy
    simpa only [OpenPartialHomeomorph.symm_symm, eq, Function.comp_apply] using hy

lemma branch_chart (hf : AnalyticAt ℂ f x) {k : ℕ} (hk : 0 < k)
    (ho : analyticOrderAt (deriv f) x + 1 = ↑k) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, x ∈ e.source ∧ e x = 0 ∧
      AnalyticAt ℂ e x ∧ ∀ᶠ y in 𝓝 x, f y - f x = e y ^ k := by
  rw [hf.analyticOrderAt_deriv_add_one] at ho
  obtain ⟨g, hg, gn, h⟩ := (hf.sub analyticAt_const).analyticOrderAt_eq_natCast.mp ho
  obtain ⟨v, hv, vn, hroot⟩ := root hg gn hk
  have h1 : AnalyticAt ℂ (fun z => (z - x) * v z) x :=
    (analyticAt_id.sub analyticAt_const).mul hv
  have hd : HasDerivAt (fun z => (z - x) * v z) (v x) x := by
    simpa using! ((hasDerivAt_id' x).sub_const x).mul hv.differentiableAt.hasDerivAt
  obtain ⟨e, hx, eq⟩ := oph h1 (hd.deriv.trans_ne vn)
  refine ⟨e, hx, by simp [eq], eq.symm ▸ h1, ?_⟩
  filter_upwards [h, hroot] with y hy hr
  simp only [Pi.sub_apply, smul_eq_mul] at hy
  rw [hy, eq, mul_pow, hr]

end

/-! ## Change of charts and orders -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (η : Riemann X) {x : X} {e d : OpenPartialHomeomorph X ℂ}

include η in
lemma lpc : LocallyPathConnectedSpace X := by
  let := η.atlas
  exact ChartedSpace.locallyPathConnectedSpace ℂ X

lemma cover (x) : ∃ e ∈ η.charts, x ∈ e.source :=
  ⟨_, η.atlas.chart_mem_atlas x, η.atlas.mem_chart_source x⟩

lemma transition (he : e ∈ η.charts) (hd : d ∈ η.charts)
    (hx : x ∈ e.source) (hx' : x ∈ d.source) :
    AnalyticAt ℂ (d ∘ e.symm) (e x) := by
  let := η.atlas
  have : IsManifold 𝓘(ℂ) 1 X := η.manifold
  let t := e.symm ≫ₕ d
  have hm : t ∈ contDiffGroupoid 1 𝓘(ℂ) := HasGroupoid.compatible he hd
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hm
  have hb : ContDiffOn ℂ 1 (𝓘(ℂ) ∘ t ∘ 𝓘(ℂ).symm)
      (𝓘(ℂ).symm ⁻¹' t.source ∩ range 𝓘(ℂ)) := hm.1
  have ha : ContDiffOn ℂ 1 t t.source := by simpa using hb
  exact ((ha.differentiableOn (by simp)).analyticOnNhd t.open_source) _
    ⟨e.map_source hx, show e.symm (e x) ∈ d.source by rwa [e.left_inv hx]⟩

lemma maps_id : η.Maps η id :=
  fun _ he _ hd _ hx hx' => ⟨η.transition he hd hx hx', η.compat he hd _ ⟨hx, hx'⟩⟩

variable {η} {ν : Riemann Y}

lemma Maps.order_coeff {φ : X ≃ₜ Y} (h : η.Maps ν φ)
    {d : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ η.charts) (hd : d ∈ ν.charts) (hx : x ∈ e.source)
    (hx' : φ x ∈ d.source) :
    analyticOrderAt (η.coeff e) (e x) = analyticOrderAt (ν.coeff d) (d (φ x)) := by
  let t := e.symm ≫ₕ φ.toOpenPartialHomeomorph ≫ₕ d
  have ht : e x ∈ t.source := by
    refine ⟨e.map_source hx, mem_univ _, show φ (e.symm (e x)) ∈ d.source by rwa [e.left_inv hx]⟩
  have htx : t (e x) = d (φ x) := congrArg (d ∘ φ) (e.left_inv hx)
  have heq : η.coeff e =ᶠ[𝓝 (e x)] (ν.coeff d ∘ t) * deriv t := by
    filter_upwards [t.open_source.mem_nhds ht] with z hz
    have H := (h e he d hd (e.symm z) (e.map_target hz.1) hz.2.2).2
    rw [e.right_inv hz.1] at H
    exact H
  have ha : AnalyticAt ℂ (ν.coeff d) (t (e x)) := htx.symm ▸ ν.hol hd _ (d.map_source hx')
  rw [analyticOrderAt_congr heq, order_pull ht (h e he d hd x hx hx').1 ha, htx]

variable (η)

def ord (x : X) : ℕ∞ :=
  analyticOrderAt (η.coeff (η.atlas.chartAt x)) (η.atlas.chartAt x x)

lemma ord_eq (he : e ∈ η.charts) (hx : x ∈ e.source) :
    η.ord x = analyticOrderAt (η.coeff e) (e x) :=
  Maps.order_coeff (φ := Homeomorph.refl X) η.maps_id (η.atlas.chart_mem_atlas x) he
    (η.atlas.mem_chart_source x) hx

lemma ord_ne_top [PreconnectedSpace X] (x) : η.ord x ≠ ⊤ := by
  have hl : IsLocallyConstant (fun y => η.ord y ≠ ⊤) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    obtain ⟨e, he, hy⟩ := η.cover y
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hy))
    have pc := (convex_ball (e y) r).isPreconnected
    have ha {a b} := ((η.hol he).mono hs).analyticOrderAt_ne_top_of_isPreconnected pc (x := a) (y := b)
    filter_upwards [e.open_source.mem_nhds hy, (e.continuousAt hy) (Metric.ball_mem_nhds _ hr)]
      with z hz hb
    rw [η.ord_eq he hy, η.ord_eq he hz]
    exact propext ⟨ha hb (Metric.mem_ball_self hr), ha (Metric.mem_ball_self hr) hb⟩
  obtain ⟨e, he, z, hz, hn⟩ := η.nonzero
  rw [hl.apply_eq_of_preconnectedSpace x (e.symm z),
    η.ord_eq he (e.map_target hz), e.right_inv hz,
    analyticOrderAt_eq_zero.mpr (.inr hn)]
  simp

lemma coeff_order_ne_top [PreconnectedSpace X]
    (he : e ∈ η.charts) (hx : x ∈ e.source) :
    analyticOrderAt (η.coeff e) (e x) ≠ ⊤ :=
  η.ord_eq he hx ▸ η.ord_ne_top x

lemma profile [CompactSpace X] [ConnectedSpace X]
    (marks : Set X) (hm : η.Marked marks) :
    PathConnectedSpace X ∧ LocallyPathConnectedSpace X ∧ SecondCountableTopology X ∧
    ∃ k, (∀ x, 0 < k x) ∧ (∀ x, x ∉ marks → k x = 1) ∧ η.Orders k := by
  have := η.lpc
  let := η.atlas
  refine ⟨?_, η.lpc, ChartedSpace.secondCountable_of_sigmaCompact ℂ X,
      fun x => (η.ord x).toNat + 1, fun _ => Nat.succ_pos _, ?_, ?_⟩
  · exact PathConnectedSpace.of_locallyPathConnectedSpace
  · intro x hx
    obtain ⟨e, he, h⟩ := η.cover x
    simp [η.ord_eq he h, analyticOrderAt_eq_zero.mpr (.inr (mt (hm e he x h) hx))]
  · intro e he x hx
    rw [← η.ord_eq he hx]
    simp [ENat.natCast_toNat (η.ord_ne_top x)]

/-! ## Local primitives -/

def HasD (f : X → ℂ) (x : X) : Prop :=
  ∀ e ∈ η.charts, x ∈ e.source →
    HasDerivAt (f ∘ e.symm) (η.coeff e (e x)) (e x)

lemma hasD_of_chart {f : X → ℂ} (hd : d ∈ η.charts) (hx : x ∈ d.source)
    (h : HasDerivAt (f ∘ d.symm) (η.coeff d (d x)) (d x)) :
    η.HasD f x := by
  intro e he hx'
  rw [η.compat he hd _ ⟨hx', hx⟩]
  have hae := η.transition he hd hx' hx
  have hc := h.comp_of_eq _ hae.differentiableAt.hasDerivAt
    (congrArg d (e.left_inv hx').symm)
  exact hc.congr_of_eventuallyEq ((e.tendsto_symm hx').eventually
    (d.eventually_left_inverse hx) |>.mono fun _ hz => (congrArg f hz).symm)

lemma hasD_exists (x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ f, ∀ y ∈ U, η.HasD f y := by
  obtain ⟨e, he, hx⟩ := η.cover x
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  obtain ⟨f, hf⟩ := ((η.hol he).mono hs).differentiableOn.isExactOn_ball
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) r,
    e.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hx, Metric.mem_ball_self hr⟩, f ∘ e,
    fun y hy => η.hasD_of_chart he hy.1 ((hf _ hy.2).congr_of_eventuallyEq
      ((e.symm.eventually_left_inverse (hs hy.2)).mono fun _ h => congrArg f h))⟩

variable {η} {f g : X → ℂ}

lemma eventually_deriv
    (hf : ∀ᶠ y in 𝓝 x, η.HasD f y) (he : e ∈ η.charts) (hx : x ∈ e.source) :
    AnalyticAt ℂ (f ∘ e.symm) (e x) ∧
    deriv (f ∘ e.symm) =ᶠ[𝓝 (e x)] η.coeff e := by
  have h : ∀ᶠ z in 𝓝 (e x), HasDerivAt (f ∘ e.symm) (η.coeff e z) z := by
    filter_upwards [(e.tendsto_symm hx).eventually hf,
      e.open_target.mem_nhds (e.map_source hx)] with z h hz
    simpa only [e.right_inv hz] using h e he (e.map_target hz)
  exact ⟨DifferentiableOn.analyticAt (s := {z | HasDerivAt (f ∘ e.symm) (η.coeff e z) z})
    (fun _ hz => (HasDerivAt.differentiableAt hz).differentiableWithinAt) h,
    h.mono fun _ hz => hz.deriv⟩

lemma hasD_unique (hf : ∀ᶠ y in 𝓝 x, η.HasD f y)
    (hg : ∀ᶠ y in 𝓝 x, η.HasD g y) :
    ∀ᶠ y in 𝓝 x, f y - f x = g y - g x := by
  obtain ⟨e, he, hx⟩ := η.cover x
  obtain ⟨ha, ha'⟩ := eventually_deriv hf he hx
  obtain ⟨hb, hb'⟩ := eventually_deriv hg he hx
  let h := (f ∘ e.symm) - (g ∘ e.symm)
  have hc : AnalyticAt ℂ h (e x) := ha.sub hb
  have hz : analyticOrderAt (deriv h) (e x) = ⊤ := by
    rw [analyticOrderAt_eq_top]
    filter_upwards [ha.eventually_analyticAt, hb.eventually_analyticAt, ha'.trans hb'.symm]
      with z h1 h2 heq
    exact (deriv_sub h1.differentiableAt h2.differentiableAt).trans (sub_eq_zero.mpr heq)
  have hc' := hc.analyticOrderAt_deriv_add_one.symm
  rw [hz, top_add, analyticOrderAt_eq_top] at hc'
  filter_upwards [(e.continuousAt hx).eventually hc', e.eventually_left_inverse hx]
    with y hy heq
  rw [sub_eq_sub_iff_sub_eq_sub]
  simpa only [h, Pi.sub_apply, Function.comp_apply, e.left_inv hx, heq] using sub_eq_zero.mp hy

/-! ## Integration -/

variable {c : Cocycle X ℂ}

lemma integrates_iff :
    η.Integrates c ↔
      ∀ x, ∃ U ∈ 𝓝 x, ∃ f, Primitive c U f ∧ ∀ y ∈ U, η.HasD f y := by
  constructor
  · intro h x
    obtain ⟨e, he, hx⟩ := η.cover x
    obtain ⟨U, hu, hs, f, hf, hd⟩ := h e he x hx
    exact ⟨U, hu, f, hf, fun _ hy => η.hasD_of_chart he (hs hy) (hd _ hy)⟩
  · intro h e he x hx
    obtain ⟨U, hu, f, hf, hd⟩ := h x
    exact ⟨_, inter_mem hu (e.open_source.mem_nhds hx), inter_subset_right, f,
      hf.mono inter_subset_left, fun _ hy => hd _ hy.1 e he hy.2⟩

lemma exists_integrates (η : Riemann X) : ∃ c, η.Integrates c := by
  have := η.lpc
  choose U ho hu f hf using η.hasD_exists
  obtain ⟨c, hc⟩ := glue ho (fun x => ⟨x, hu x⟩) f fun i j _ hi hj => hasD_unique
    (eventually_of_mem ((ho i).mem_nhds hi) (hf i))
    (eventually_of_mem ((ho j).mem_nhds hj) (hf j))
  exact ⟨c, integrates_iff.mpr (fun x =>
    ⟨U x, (ho x).mem_nhds (hu x), f x, hc x, hf x⟩)⟩

lemma Integrates.unique {c' : Cocycle X ℂ} (h : η.Integrates c) (h' : η.Integrates c') :
    c = c' := by
  apply Cocycle.local_ext
  intro x
  obtain ⟨U, hu, f, hf, hf'⟩ := integrates_iff.mp h x
  obtain ⟨V, hv, g, hg, hg'⟩ := integrates_iff.mp h' x
  have heq := hasD_unique (eventually_of_mem hu hf') (eventually_of_mem hv hg')
  refine ⟨_, inter_mem (inter_mem hu hv) heq, fun y z p hp => ?_⟩
  have a : f y - f x = g y - g x := (hp p.source_mem_range).2
  have b : f z - f x = g z - g x := (hp p.target_mem_range).2
  rw [hf p (fun _ hy => (hp hy).1.1), hg p (fun _ hy => (hp hy).1.2)]
  simpa using congrArg₂ (· - ·) b a

variable {d' : Cocycle Y ℂ}

lemma Maps.hasD {φ : C(X,Y)} (h : η.Maps ν φ)
    {g : Y → ℂ} (hg : ν.HasD g (φ x)) :
    η.HasD (g ∘ φ) x := by
  intro e he hx
  obtain ⟨d, hd, hx'⟩ := ν.cover (φ x)
  obtain ⟨ha, hm⟩ := h e he d hd x hx hx'
  rw [hm]
  refine ((hg d hd hx').comp_of_eq _ ha.differentiableAt.hasDerivAt
    (congrArg (d ∘ φ) (e.left_inv hx).symm)).congr_of_eventuallyEq ?_
  filter_upwards [((φ.continuous.tendsto _).comp (e.tendsto_symm hx)).eventually
    (d.eventually_left_inverse hx')] with z hz
  exact congrArg g hz.symm

lemma Maps.integrates {φ : C(X,Y)} (h : η.Maps ν φ) (hd : ν.Integrates d') :
    η.Integrates (d'.pull φ) := by
  apply integrates_iff.mpr
  intro x
  obtain ⟨U, hu, g, hg, hg'⟩ := integrates_iff.mp hd (φ x)
  exact ⟨φ ⁻¹' U, φ.continuous.continuousAt hu, g ∘ φ, hg.pull (fun _ hx => hx),
    fun _ hx => h.hasD (hg' _ hx)⟩

lemma maps_of_pull [PreconnectedSpace Y] (φ : X ≃ₜ Y)
    (hd : ν.Integrates d') (hp : η.Integrates (d'.pull ⟨φ, φ.continuous⟩)) :
    η.Maps ν φ := by
  have := η.lpc
  intro e he d hd' x hx hx'
  obtain ⟨U, hu, f, hf, hf'⟩ := integrates_iff.mp hp x
  obtain ⟨V, hv, g, hg, hg'⟩ := integrates_iff.mp hd (φ x)
  let t := e.symm ≫ₕ φ.toOpenPartialHomeomorph ≫ₕ d
  have ht : e x ∈ t.source :=
    ⟨e.map_source hx, mem_univ _, show φ (e.symm (e x)) ∈ d.source by rwa [e.left_inv hx]⟩
  have tx : t (e x) = d (φ x) := congrArg (d ∘ φ) (e.left_inv hx)
  let a := g (φ x) - f x
  have heq : (fun z => (f ∘ e.symm) z + a) =ᶠ[𝓝 (e x)] (g ∘ d.symm) ∘ t := by
    have h := (hf.add_const a).eventually_eq (hg.pull (s := φ ⁻¹' V) (fun _ hy => hy))
      hu (φ.continuous.continuousAt hv) (by simp [a])
    filter_upwards [(e.tendsto_symm hx).eventually h, t.open_source.mem_nhds ht] with z hz htz
    exact hz.trans (congrArg g (d.left_inv htz.2.2).symm)
  obtain ⟨ha, _⟩ := eventually_deriv (eventually_of_mem hu hf') he hx
  obtain ⟨hb, hb'⟩ := eventually_deriv (eventually_of_mem hv hg') hd' hx'
  have hm := analytic_of_comp ht (tx.symm ▸ hb)
    (by rw [tx, analyticOrderAt_congr hb']; exact ν.coeff_order_ne_top hd' hx')
    ((ha.add analyticAt_const).congr heq)
  refine ⟨hm, ?_⟩
  exact (((hf' x (mem_of_mem_nhds hu) e he hx).add_const a).congr_of_eventuallyEq heq.symm).unique
    ((hg' _ (mem_of_mem_nhds hv) d hd' hx').comp_of_eq _
      hm.differentiableAt.hasDerivAt tx.symm)

lemma iso [PreconnectedSpace X] [PreconnectedSpace Y]
    (h : η.Integrates c) (h' : ν.Integrates d')
    (φ : X ≃ₜ Y) :
    ((η.Maps ν φ ∧ ν.Maps η φ.symm) ↔
      ∀ ⦃x y⦄ (p : Curves.πpath x y), d'.ev (p.map ⟨φ, φ.continuous⟩) = c.ev p) := by
  constructor
  · rintro ⟨hφ,-⟩ x y p
    rw [← (Maps.integrates (φ := ⟨φ, φ.continuous⟩) hφ h').unique h]
    rfl
  · intro hp
    have hc : d'.pull ⟨φ, φ.continuous⟩ = c := Cocycle.ext (fun p => hp p)
    refine ⟨maps_of_pull φ h' (hc.symm ▸ h), maps_of_pull φ.symm h ?_⟩
    have he : c.pull ⟨φ.symm, φ.symm.continuous⟩ = d' := by
      rw [← hc]
      ext x y p
      induction p with | mk p =>
      exact d'.congr_path ((p.map φ.symm.continuous).map φ.continuous)
        p (fun _ => φ.apply_symm_apply _)
    rwa [he]

/-! ## From Riemann to translation surfaces -/

lemma Integrates.isForm {B : Profile} {η : Riemann B.X} {c : Cocycle B.X ℂ}
    (h : η.Integrates c) (ho : η.Orders B.k) : IsForm B c := by
  intro x
  obtain ⟨e, he, hx⟩ := η.cover x
  obtain ⟨U, hu, f, hf, hf'⟩ := integrates_iff.mp h x
  obtain ⟨ha, ha'⟩ := eventually_deriv (eventually_of_mem hu hf') he hx
  obtain ⟨t, ht, hz, -, heq⟩ := branch_chart ha (B.k_pos x)
    (by rw [analyticOrderAt_congr ha', ho e he x hx])
  have heq' : (fun y => f y - f x) =ᶠ[𝓝 x] fun y => t (e y) ^ B.k x := by
    filter_upwards [(e.continuousAt hx).eventually heq, e.eventually_left_inverse hx]
      with y hy hye
    simpa only [Function.comp_apply, hye, e.left_inv hx] using hy
  obtain ⟨V, hs, hv, hxv⟩ := mem_nhds_iff.mp (inter_mem hu heq')
  let w := (e ≫ₕ t).restr V
  have hw : w.source = (e ≫ₕ t).source ∩ V := by
    simp only [w, OpenPartialHomeomorph.restr_source, hv.interior_eq]
  refine ⟨w, hw.symm ▸ ⟨⟨hx,ht⟩, hxv⟩, hz, ?_⟩
  rw [hw]
  exact ((hf.sub_const (f x)).mono (fun _ hy => (hs hy.2).1)).congr
    (fun _ hy => (hs hy.2).2)

lemma represent {B : Profile} (η : Riemann B.X) (ho : η.Orders B.k) :
    η.Marked B.marks ∧ ∃! α : Raw B, η.Integrates α.c := by
  constructor
  · intro e he x hx hz
    by_contra hn
    have h := ho e he x hx
    rw [B.k_one hn, Nat.cast_one] at h
    exact analyticOrderAt_ne_zero.mpr
      ⟨η.hol he _ (e.map_source hx), hz⟩ (by simpa using h)
  · obtain ⟨c,h⟩ := η.exists_integrates
    exact ⟨⟨c, h.isForm ho⟩, h, fun _ h' => Raw.ext (Integrates.unique h' h)⟩

end Riemann

/-! ## The canonical Riemann surface -/

namespace Raw

variable {B : Profile} (α : Raw B)

-- Atlas all centered charts. Recover center of member as inverse image of zero.
@[implicit_reducible] def atlas : ChartedSpace ℂ B.X where
  atlas := {e | Centered B α.c (e.symm 0) e}
  chartAt x := (α.isForm x).choose
  mem_chart_source x := (α.isForm x).choose_spec.mem
  chart_mem_atlas x := by
    let h := (α.isForm x).choose_spec
    exact (show Centered B α.c _ _ from h.symm_zero.symm ▸ h)

def centeredCoeff (B : Profile) (e : OpenPartialHomeomorph B.X ℂ) (z : ℂ) : ℂ :=
  B.k (e.symm 0) * z ^ (B.k (e.symm 0) - 1)

variable {e d : OpenPartialHomeomorph B.X ℂ}

private lemma coeff_ne {z : ℂ} (hz : z ≠ 0) : centeredCoeff B e z ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (B.k_pos _).ne') (pow_ne_zero _ hz)

private lemma coeff_zero_order (e : OpenPartialHomeomorph B.X ℂ) :
    analyticOrderAt (centeredCoeff B e) 0 + 1 = ↑(B.k (e.symm 0)) := by
  set k := B.k (e.symm 0)
  have hk : 0 < k := B.k_pos _
  have hf : AnalyticAt ℂ (id ^ k) (0 : ℂ) := analyticAt_id.pow _
  have he : deriv (id ^ k) = centeredCoeff B e := funext fun z => (hasDerivAt_pow k z).deriv
  rw [← he, hf.analyticOrderAt_deriv_add_one]
  rw [show (id ^ k) (0 : ℂ) = 0 from zero_pow hk.ne']
  simp only [sub_zero,
    analyticOrderAt_pow analyticAt_id, analyticOrderAt_id, nsmul_eq_mul, mul_one]

private lemma coeff_order_ne_top (e : OpenPartialHomeomorph B.X ℂ) (z : ℂ) :
    analyticOrderAt (centeredCoeff B e) z ≠ ⊤ := by
  obtain rfl|hz := eq_or_ne z 0
  · intro h
    have h1 := coeff_zero_order e
    rw [h, top_add] at h1
    simp at h1
  · rw [analyticOrderAt_eq_zero.mpr (.inr (coeff_ne hz))]
    simp

private lemma compatible (he : e ∈ α.atlas.atlas) (hd : d ∈ α.atlas.atlas) {x}
    (hx : x ∈ e.source) (hx' : x ∈ d.source) :
    AnalyticAt ℂ (d ∘ e.symm) (e x) ∧
      centeredCoeff B e (e x) =
        centeredCoeff B d (d x) * deriv (d ∘ e.symm) (e x) := by
  let k := B.k (e.symm 0)
  let l := B.k (d.symm 0)
  let t := e.symm ≫ₕ d
  have tx : t (e x) = d x := congrArg d (e.left_inv hx)
  let a := d x ^ l - e x ^ k
  have h : (fun z => z ^ k + a) =ᶠ[𝓝 (e x)] (· ^ l) ∘ t := by
    have hp := ((Centered.prim he).add_const a).eventually_eq (Centered.prim hd)
      (e.open_source.mem_nhds hx) (d.open_source.mem_nhds hx') (by simp [a,k,l])
    filter_upwards [e.open_target.mem_nhds (e.map_source hx),
      (e.tendsto_symm hx).eventually hp] with z hz heq
    rwa [e.right_inv hz] at heq
  have ht : e x ∈ t.source :=
    ⟨e.map_source hx, show e.symm (e x) ∈ d.source by rwa [e.left_inv hx]⟩
  have hder : deriv (· ^ l) = centeredCoeff B d :=
    funext fun z => (hasDerivAt_pow l z).deriv
  have ha := Riemann.analytic_of_comp ht (f := (· ^ l))
    (analyticAt_id.pow _) (by rw [hder]; exact coeff_order_ne_top _ _)
    (((analyticAt_id.pow k).add analyticAt_const).congr h)
  refine ⟨ha, ?_⟩
  exact (((hasDerivAt_pow k (e x)).add_const a).congr_of_eventuallyEq h.symm).unique
    ((hasDerivAt_pow l (d x)).comp_of_eq _ ha.differentiableAt.hasDerivAt tx.symm)

def riemann : Riemann B.X where
  atlas := α.atlas
  manifold := by
    let := α.atlas
    apply isManifold_of_contDiffOn
    intro e d he hd z hz
    have hx : z ∈ e.target := hz.1.1
    have h := (α.compatible he hd (e.map_target hx) hz.1.2).1
    rw [e.right_inv hx] at h
    exact h.contDiffAt.contDiffWithinAt
  coeff := centeredCoeff B
  hol _ _ _ _ := analyticAt_const.mul (analyticAt_id.pow _)
  compat _ _ he hd _ hx := by exact (α.compatible he hd hx.1 hx.2).2
  nonzero := by
    obtain ⟨x,-⟩ := B.nonempty
    let w := α.atlas.chartAt x
    have hw := α.atlas.chart_mem_atlas x
    obtain ⟨z, hz, hn⟩ := (frequently_mem_iff_neBot.mpr
      (inferInstance : (𝓝[≠] (0 : ℂ)).NeBot)).and_eventually
      (eventually_mem_set.mpr (w.open_target.mem_nhds (Centered.target hw)))
        |>.exists
    exact ⟨w, hw, z, hn, coeff_ne hz⟩

lemma centered_chart {α : Raw B} {x} (he : Centered B α.c x e) :
    e ∈ α.riemann.charts :=
  show Centered B α.c (e.symm 0) e from he.symm_zero.symm ▸ he

lemma coeff_riemann {α : Raw B} {x} (he : Centered B α.c x e) (z : ℂ) :
    α.riemann.coeff e z = (B.k x : ℂ) * z ^ (B.k x - 1) := by
  simp [riemann, centeredCoeff, he.symm_zero]

lemma orders_riemann : α.riemann.Orders B.k := by
  intro d hd x hx
  obtain ⟨e, he⟩ := α.isForm x
  rw [← α.riemann.ord_eq hd hx,
    α.riemann.ord_eq (centered_chart he) he.mem, he.zero]
  exact (coeff_zero_order e).trans (by rw [he.symm_zero])

lemma integrates_riemann : α.riemann.Integrates α.c := by
  intro e he x hx
  refine ⟨e.source, e.open_source.mem_nhds hx, .rfl, _, Centered.prim he, fun y hy => ?_⟩
  exact (hasDerivAt_pow _ (e y)).congr_of_eventuallyEq
    ((e.symm.eventually_left_inverse (e.map_source hy)).mono fun _ hz => congrArg (· ^ _) hz)

end Raw

/-! ## Area -/

lemma measurable_cover_induction {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (A : Set X) (P : Set X → Prop)
    (h0 : P ∅)
    (hu : ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → s ⊆ A → t ⊆ A →
      Disjoint s t → P s → P t → P (s ∪ t))
    (hl : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ ⦃s⦄, MeasurableSet s → s ⊆ A → s ⊆ U → P s)
    {s : Set X} (hm : MeasurableSet s) (hs : s ⊆ A) : P s := by
  let Q (t : Set X) := ∃ U, t ⊆ U ∧ MeasurableSet U ∧
    ∀ ⦃s⦄, MeasurableSet s → s ⊆ A → s ⊆ U → P s
  suffices h : Q univ by
    obtain ⟨U, hU, -, h⟩ := h
    exact h hm hs ((subset_univ _).trans hU)
  refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
  · exact ⟨∅, .rfl, .empty, fun _ _ _ he => (subset_empty_iff.mp he).symm ▸ h0⟩
  · rintro s t h ⟨U,hs,hU⟩
    exact ⟨U,h.trans hs,hU⟩
  · rintro u v ⟨U,hs,hU,hU'⟩ ⟨V,ht,hV,hV'⟩
    refine ⟨_, union_subset_union hs ht, hU.union hV, fun s hm ha h => ?_⟩
    rw [← inter_union_sdiff s U]
    have hi := (inter_subset_left (t := U)).trans ha
    have hd := (sdiff_subset (t := U)).trans ha
    exact hu (hm.inter hU) (hm.diff hU) hi hd
      (disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
      (hU' (hm.inter hU) hi inter_subset_right)
      (hV' (hm.diff hU) hd fun _ hx => (h hx.1).resolve_left hx.2)
  · intro x _
    obtain ⟨U,hU,h⟩ := hl x
    exact ⟨interior U, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hU),
      interior U, .rfl, isOpen_interior.measurableSet,
      fun _ hm ha hs => h hm ha (hs.trans interior_subset)⟩

lemma meas_image_oph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) {s} (hm : MeasurableSet s) (hs : s ⊆ e.source) :
    MeasurableSet (e '' s) := by
  rw [e.image_eq_target_inter_inv_preimage hs, ← Subtype.image_preimage_val]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image'
    (e.symm.continuousOn.domRestrict.measurable hm)

lemma det_of_hasDeriv {f : ℂ → ℂ} {x f' : ℂ} (h : HasDerivAt f f' x) :
    (fderiv ℝ f x).det = ‖f'‖ ^ 2 := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv, ← Complex.normSq_eq_norm_sq,
    ← Algebra.norm_complex_apply, Algebra.norm_apply]
  refine congrArg LinearMap.det (LinearMap.ext fun z => ?_)
  exact mul_comm z f'

namespace Riemann

variable [Geometry] {B : Profile} {α : Raw B} {η : Riemann B.X}

lemma Integrates.hasArea (h : η.Integrates α.c) : η.HasArea α.vol := by
  intro e he s hs hm
  refine measurable_cover_induction e.source
    (fun t => α.vol t = ∫⁻ z in e '' t, ENNReal.ofReal (‖η.coeff e z‖ ^ 2))
    (by simp) ?_ ?_ hm hs
  · intro u v _ hv hu' hv' hd h1 h2
    have hd' : Disjoint (e '' u) (e '' v) := by
      rw [disjoint_left] at hd ⊢
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
      exact hd ((e.injOn (hu' hx) (hv' hy) heq.symm) ▸ hx) hy
    rw [measure_union hd hv, h1, h2, image_union, lintegral_union (meas_image_oph e hv hv') hd']
  intro x
  obtain ⟨w, hw⟩ := α.isForm x
  refine ⟨_, hw.nhds, ?_⟩
  intro u hm he' hw'
  let t := e.symm ≫ₕ w
  have hsub : e '' u ⊆ t.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨e.map_source (he' hy), show e.symm (e y) ∈ w.source by
      rw [e.left_inv (he' hy)]; exact hw' hy⟩
  have im : t '' (e '' u) = w '' u := by
    rw [image_image]
    exact EqOn.image_eq (fun _ hy => congrArg w (e.left_inv (he' hy)))
  have hmorph : η.Maps α.riemann id := by
    refine maps_of_pull (Homeomorph.refl _) α.integrates_riemann ?_
    have hp : α.c.pull (ContinuousMap.id _) = α.c := by
      ext; rw [Cocycle.pull_ev, Curves.πpath.map_id]; rfl
    exact (show η.Integrates (α.c.pull (ContinuousMap.id _)) from hp.symm ▸ h)
  have hv (y) (hy : y ∈ u) :
      DifferentiableAt ℂ t (e y) ∧
      η.coeff e (e y) = α.riemann.coeff w (w y) * deriv t (e y) := by
    obtain ⟨ha,hc⟩ := hmorph e he w (Raw.centered_chart hw) y (he' hy) (hw' hy)
    exact ⟨ha.differentiableAt, hc⟩
  have hd : ∀ z ∈ e '' u, HasFDerivWithinAt t (fderiv ℝ t z) (e '' u) z := by
    rintro _ ⟨y,hy,rfl⟩
    exact ((hv _ hy).1.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have me := meas_image_oph e hm he'
  rw [α.vol_uniformizer hw hw' hm, ← im,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume me hd (t.injOn.mono hsub)]
  apply setLIntegral_congr_fun me
  rintro _ ⟨y,hy,rfl⟩
  have ty : t (e y) = w y := congrArg w (e.left_inv (he' hy))
  beta_reduce
  rw [det_of_hasDeriv (hv _ hy).1.hasDerivAt, abs_of_nonneg (sq_nonneg _), ty, (hv _ hy).2,
    Raw.coeff_riemann hw, norm_mul ((B.k x : ℂ) * _), mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

lemma Integrates.hasArea_iff (h : η.Integrates α.c) (μ : Measure B.X) :
    η.HasArea μ ↔ μ = α.vol := by
  refine ⟨fun hm => Measure.ext (fun _ hs => ?_), fun he => he.symm ▸ h.hasArea⟩
  refine measurable_cover_induction univ (fun t => μ t = α.vol t)
    (by simp) ?_ ?_ hs (subset_univ _)
  · intro _ _ _ ht _ _ hd h1 h2
    rw [measure_union hd ht, measure_union hd ht, h1, h2]
  · intro x
    obtain ⟨e, he, hx⟩ := η.cover x
    exact ⟨_, e.open_source.mem_nhds hx, fun t ht _ hs =>
      (hm e he t hs ht).trans (h.hasArea e he t hs ht).symm⟩

end Riemann

theorem RiemannBridge.assemblyStep [Geometry] : RiemannBridge where
  profile η := η.profile
  represent := Riemann.represent
  all α := ⟨_, α.orders_riemann, α.integrates_riemann⟩
  area _ _ h := h.hasArea_iff
  iso η ν _ _ ho ho' h h' φ := by
    refine ⟨Riemann.iso h h' φ, fun hm x => ?_⟩
    obtain ⟨e, he, hx⟩ := η.cover x
    obtain ⟨d, hd, hx'⟩ := ν.cover (φ x)
    apply_fun ((↑) : ℕ → ℕ∞)
    · rw [← ho' d hd _ hx', ← ho e he _ hx, hm.order_coeff he hd hx hx']
    · exact Nat.cast_injective

end OAI.NumberTheory.Transcendence.Arcs.Surface
