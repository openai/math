module

public import OAI.Yamabe.TorusCap.BoundaryGaugeParallel
public import OAI.Yamabe.TorusCap.BoundaryFieldReference
public import OAI.Yamabe.Manifolds.TorusCharts
import Mathlib.Topology.Algebra.OpenSubgroup
import OAI.Yamabe.Manifolds.Lie.Exponential
import OAI.Yamabe.TorusCap.Hexagonal.Basic
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Constancy
import OAI.Yamabe.TorusCap.SpinGeometry.SpinAxialIdentities
import OAI.Yamabe.Gauge.ActionDifferential

namespace OAI

set_option autoImplicit false

noncomputable section
namespace Yamabe.TorusCap
open Manifolds Monopole Gauge Filter Topology Set

/-! ## Auxiliary facts -/

lemma mem_range_dLie_iff {G H : Type*}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    (f : G →G H) (hf : IsInducing f) (x : Lie H) :
    x ∈ f.dLie.range ↔ ∀ t : ℝ, Lie.exp H (t • x) ∈ Set.range f := by
  change (∃ y, f.dLie y = x) ↔ _
  constructor
  · rintro ⟨y, rfl⟩ t
    exact ⟨Lie.exp G (t • y), by rw [f.map_exp, map_smul]⟩
  · intro h
    choose g hg using h
    have hsm : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t • x) :=
        continuous_id'.smul continuous_const
      simpa [ContinuousAt] using hc.continuousAt (x := 0)
    have ht : Tendsto g (𝓝 0) (𝓝 1) := by
      rw [hf.tendsto_nhds_iff, map_one, show ⇑f ∘ g = fun t => Lie.exp H (t • x) from funext hg]
      exact (Lie.tendsto_exp H).comp hsm

    have he : ∀ᶠ t : ℝ in 𝓝 0, f.dLie (Lie.log G (g t)) = t • x := by
      filter_upwards [ht.eventually f.map_log_ee, hsm.eventually (Lie.log_exp_ee H)] with t h1 h2
      rw [h1, hg, h2]
    obtain ⟨t, he, ht⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    change t ≠ 0 at ht
    exact ⟨t⁻¹ • Lie.log G (g t), by rw [map_smul, he, inv_smul_smul₀ ht]⟩

lemma clm_ext_hex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (Fin 3 → ℝ) →L[ℝ] E}
    (h : ∀ i, f (Hexagonal.e i) = g (Hexagonal.e i)) : f = g := by
  apply ContinuousLinearMap.ext
  intro x
  have hsum : ∑ i, Hexagonal.hex x i • Hexagonal.e i = x := by
    apply Hexagonal.hex.injective
    simp only [map_sum, map_smul, Hexagonal.hex_e, ← Pi.single_smul', smul_eq_mul, mul_one]
    exact Finset.univ_sum_single _
  conv_lhs => rw [← hsum]
  conv_rhs => rw [← hsum]
  simp only [map_sum, map_smul, h]

section
variable {Y G H U : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  (ev : U →* Y → G) (he : Continuous fun p : U × Y => ev p.1 p.2)
  (π : H →* G) (hc : IsCoveringMap π)
include he hc

private theorem exists_lift {g : U} (hg : g ∈ connectedComponent (1 : U)) :
    ∃ f : Y → H, Continuous f ∧ ∀ y, π (f y) = ev g y := by
  let L : Subgroup U :=
    { carrier := {g | ∃ f : Y → H, Continuous f ∧ ∀ y, π (f y) = ev g y}
      one_mem' := ⟨fun _ => 1, continuous_const, by simp⟩
      mul_mem' := by
        rintro g h ⟨f, hf, hfg⟩ ⟨j, hj, hjh⟩
        exact ⟨fun y => f y * j y, hf.mul hj, by simp [hfg, hjh]⟩
      inv_mem' := by
        rintro g ⟨f, hf, hfg⟩
        exact ⟨fun y => (f y)⁻¹, hf.inv, by simp [hfg]⟩ }
  suffices hn : (L : Set U) ∈ 𝓝 (1 : U) by
    have ho := L.isOpen_of_mem_nhds hn
    exact IsClopen.connectedComponent_subset ⟨L.isClosed_of_isOpen ho, ho⟩ L.one_mem hg
  obtain ⟨e, h1, hp⟩ := hc.isLocalHomeomorph 1

  have h1' : (1 : G) ∈ e.target := by
    rw [← π.map_one, hp]
    exact e.map_source h1
  have hne : ∀ᶠ a in 𝓝 (1 : U), ∀ y ∈ (univ : Set Y), ev a y ∈ e.target :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      he.continuousAt (e.open_target.mem_nhds (by simpa using h1'))
  filter_upwards [hne] with a ha
  refine ⟨fun y => e.symm (ev a y), ?_, fun y => ?_⟩
  · have he' : Continuous (ev a) :=
      he.comp (continuous_const.prodMk continuous_id)
    exact e.continuousOn_symm.comp_continuous he' (fun y => ha y (mem_univ _))
  · rw [hp]
    exact e.right_inv (ha y (mem_univ _))

/-- If a gauge in the identity component restricts along a loop to conjugation
of a fixed group element by a fixed group-valued path, then the path endpoint
commutes with a lift. -/
theorem loop_lift_commutes {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {g : U} (hg : g ∈ connectedComponent (1 : U)) (r : T → Y) (hr : Continuous r)
    (a b : T) (hab : r a = r b)
    (k : G) (u : T → H) (hu : Continuous u) (hua : u a = 1)
    (heq : ∀ t, ev g (r t) = π (u t) * k * (π (u t))⁻¹) :
    ∃ h : H, π h = k ∧ Commute (u b) h := by
  obtain ⟨f, hf, hπ⟩ := exists_lift ev he π hc hg
  let h := f (r a)
  have hh : π h = k := by simp [h, hπ, heq, hua]

  refine ⟨h, hh, ?_⟩
  have e : (fun t => u t * h * (u t)⁻¹) = (fun t => f (r t)) :=
    hc.eq_of_comp_eq ((hu.mul continuous_const).mul hu.inv) (hf.comp hr)
      (by ext t; simp [hh, hπ, heq]) a (by simp [hua, h])
  have eb : u b * h * (u b)⁻¹ = h := (congrFun e b).trans (congrArg f hab.symm)
  exact mul_inv_eq_iff_eq_mul.mp eb

end

open scoped LieCharts in
lemma leftD_eq_iff {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    {f g : E → G} (hf : Smooth 1 f) (hg : Smooth 1 g) :
    (∀ x, Lie.logDerivative f x = Lie.logDerivative g x) ↔ ∃ k, ∀ x, f x = k * g x := by
  constructor
  · intro h
    let d (x : E) := f x * (g x)⁻¹
    have hz (x : E) : Lie.logDerivative d x = 0 := by
      dsimp only [d]
      rw [Lie.logDerivative_mul (hf x) (hg x).ginv, Lie.logDerivative_inv (hg x), inv_inv, h, add_neg_cancel]
    have hd : Smooth 1 d := hf.gmul hg.ginv
    refine ⟨d 0, fun x => mul_inv_eq_iff_eq_mul.mp ?_⟩
    exact diffWithin_zero_const (s := univ) (f := d) convex_univ subset_rfl uniqueDiffOnLeaves_univ
      (fun y _ => hd y) (fun y _ => hz y) (mem_univ x) (mem_univ 0)
  · rintro ⟨k, hk⟩ x
    have dz : Lie.logDerivative (fun _ => k) x = 0 := diff_const ..
    rw [funext hk, Lie.logDerivative_mul smoothAt_const (hg x), dz, ContinuousLinearMap.comp_zero, zero_add]

lemma range_in_cc {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PreconnectedSpace X]
    {f : X → Y} (hf : Continuous f)
    (x₀ : X) {y : Y} (h : f x₀ = y) (x) :
    f x ∈ connectedComponent y :=
  (isPreconnected_range hf).subset_connectedComponent ⟨x₀, h⟩ (mem_range_self x)

/-! ## Construction of gauge homomorphisms -/

public lemma parallelGauge_twrap {t : TorusAngles} {k} (h : Commute (DiagonalTorus.gauge t.diag) k)
    (x : Fin 3 → ℝ) :
    parallelGauge t k (torusQuotient x) =
      DiagonalTorus.gauge ((x 0 • t).diag) * k * (DiagonalTorus.gauge ((x 0 • t).diag))⁻¹ :=
  axialSymmetry_real h (x 0)

public lemma parallelGauge_zero (t) (k) : parallelGauge t k 0 = k := axialSymmetry_zero t k

public lemma parallelGauge_smooth {t : TorusAngles} {k} (h : Commute (DiagonalTorus.gauge t.diag) k) :
    Smooth ⊤ (parallelGauge t k) :=
  (smooth_axialSymmetry h).comp (smooth_apply 0)

def mkPara (t : TorusAngles) : CentralizerGroup t.roots →G BoundaryGauges where
  toFun k := GaugeTrace.ofSmooth _ (parallelGauge t k.val) (parallelGauge_smooth (t.comm_cen k.val_mem))
  map_one' := GaugeTrace.ext fun y => axialSymmetry_one t (y 0)
  map_mul' a b := GaugeTrace.ext fun y => axialSymmetry_mul t a.val b.val (y 0)
  smooth' := by
    apply GaugeTrace.smooth_of_uncurry
    have h : Smooth ⊤ (fun z : CentralizerGroup t.roots × Tor3 => (z.1.val, z.2 0)) :=
      (CentralizerGroup.smooth_val.comp smooth_fst).prodMk (smooth_snd.apply 0)
    exact smoothOn_univ.mp ((smoothOn_axialSymmetry t).comp h.smoothOn (fun z _ => t.comm_cen z.1.val_mem))

def mkTorusInclusion : CentralizerGroup ∅ →G BoundaryGauges where
  toFun k := GaugeTrace.ofSmooth _ (fun _ => k.val) smooth_const
  map_one' := GaugeTrace.ext fun _ => rfl
  map_mul' _ _ := GaugeTrace.ext fun _ => rfl
  smooth' := by
    apply GaugeTrace.smooth_of_uncurry
    exact CentralizerGroup.smooth_val.comp smooth_fst

public lemma parallelInclusion_eval (t) (k) (y) :
    parallelInclusion t k y = parallelGauge t k.val y := by
  have : ∃ f : CentralizerGroup t.roots →G BoundaryGauges, ∀ a z, f a z = parallelGauge t a.val z :=
    ⟨mkPara t, fun _ _ => rfl⟩
  exact Classical.epsilon_spec this k y

public lemma torusInclusion_eval (k) (y) : torusInclusion k y = k.val := by
  have : ∃ f : CentralizerGroup ∅ →G BoundaryGauges, ∀ a z, f a z = a.val :=
    ⟨mkTorusInclusion, fun _ _ => rfl⟩
  exact Classical.epsilon_spec this k y

public lemma parallelInclusion_incl (t) (k) :
    parallelInclusion t (CentralizerGroup.incl (Finset.empty_subset _) k) = torusInclusion k := by
  have h (s : ℝ) : Commute (axialTransport t s) k.val :=
    (s • t).comm_cen (Centralizer.mono (Finset.empty_subset _) k.val_mem)
  apply GaugeTrace.ext
  intro y
  rw [parallelInclusion_eval, torusInclusion_eval, CentralizerGroup.val_incl, parallelGauge, axialSymmetry]
  exact mul_inv_eq_iff_eq_mul.mpr (h _)

public lemma parallelInclusion_injective (t) : Function.Injective (parallelInclusion t) := by
  intro a b e
  apply CentralizerGroup.ext
  rw [← parallelGauge_zero t a.val, ← parallelGauge_zero t b.val, ← parallelInclusion_eval, e, parallelInclusion_eval]

public lemma torusInclusion_injective : Function.Injective torusInclusion := by
  intro a b e
  apply CentralizerGroup.ext
  rw [← torusInclusion_eval a 0, e, torusInclusion_eval]

/-! ## Stabilizer computed on universal cover -/

local notation "R3" => Fin 3 → ℝ

def u (t : TorusAngles) (x : R3) : GaugeGroup := (axialTransport t (x 0))⁻¹

lemma smooth_u (t : TorusAngles) : Smooth 1 (u t) :=
  ((smooth_axialTransport t).ginv.of_le le_top).comp (smooth_apply 0)

open scoped LieCharts in
lemma leftD_u (t : TorusAngles) (x : R3) (i : Fin 3) :
    Lie.logDerivative (u t) x (Hexagonal.e i) = (flatReference t).connection i := by
  have hPT : Smooth 1 (fun s => (axialTransport t s)⁻¹) := (smooth_axialTransport t).ginv.of_le le_top
  change diff ((fun s => (axialTransport t s)⁻¹) ∘ (fun y => y 0)) x _ = _
  rw [diff_comp (hPT _) (smooth_apply 0 x), diff_proj]
  change Lie.logDerivative (fun s => (axialTransport t s)⁻¹) (x 0) (Hexagonal.e i 0) = _
  rw [leftD_axialTransport_inv, smul_smul, a_center]
  have c : -2 * (2 * Real.pi) = -4 * Real.pi := by ring
  fin_cases i <;> simp [Hexagonal.e_zero, Hexagonal.e_one, Hexagonal.e_two, c]

def v (g : BoundaryGauges) : (R3) → GaugeGroup := (fun y => (g y)⁻¹) ∘ torusQuotient

lemma smooth_v (g : BoundaryGauges) : Smooth 1 (v g) := g.smooth_one.ginv.comp smooth_torusQuotient

open scoped LieCharts in
lemma leftD_v (g : BoundaryGauges) (x : R3) :
    Lie.logDerivative (v g) x = Lie.logDerivative (fun z => (g z)⁻¹) (torusQuotient x) := by
  rw [v, Lie.logDerivative, diff_comp g.smooth_one.ginv.smoothAt smooth_torusQuotient.smoothAt, diff_torusQuotient]
  rfl

lemma leftD_uv (t) (g : BoundaryGauges) (x : R3) (i : Fin 3) :
    Lie.logDerivative (fun y => u t y * v g y) x (Hexagonal.e i) =
      (traceGaugeAction.act g (referenceTrace t) (torusQuotient x)).connection i := by
  rw [Lie.logDerivative_mul_apply (smooth_u t x) (smooth_v g x), leftD_u, leftD_v, act_a, referenceTrace_apply,
    show (v g x)⁻¹ = g (torusQuotient x) from inv_inv _]

lemma stabilizer_iff_leftD (t) (g : BoundaryGauges) :
    traceGaugeAction.act g (referenceTrace t) = referenceTrace t ↔
      ∀ x, Lie.logDerivative (fun y => u t y * v g y) x = Lie.logDerivative (u t) x := by
  constructor
  · exact fun e x => clm_ext_hex fun i => by rw [leftD_uv, leftD_u, e, referenceTrace_apply]
  · intro h
    refine TangentialTrace.ext fun y => TangentialFiber.ext (fun i => ?_) ?_
    · rw [← torusQuotient_torusLog y, ← leftD_uv, h, leftD_u, referenceTrace_apply]
    · rw [act_v, referenceTrace_apply, v_center, map_zero]

lemma conj_aux {G : Type*} [Group G] (E g k : G) :
    E⁻¹ * g⁻¹ = k * E⁻¹ ↔ g = E * k⁻¹ * E⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, inv_eq_iff_eq_inv, mul_inv_rev, mul_inv_rev, inv_inv]

lemma stabilizer_iff_twrap (t) (g : BoundaryGauges) :
    traceGaugeAction.act g (referenceTrace t) = referenceTrace t ↔
      ∃ k, ∀ x, g (torusQuotient x) = axialTransport t (x 0) * k * (axialTransport t (x 0))⁻¹ := by
  rw [stabilizer_iff_leftD, leftD_eq_iff ((smooth_u t).gmul (smooth_v g)) (smooth_u t)]
  simp only [u, v, Function.comp_apply, conj_aux]
  symm
  exact inv_surjective.exists

lemma wrap_one : torusQuotient (1 : R3) = 0 :=
  funext fun _ => AddCircle.coe_period (1 : ℝ)

public lemma stabilizer_reference_iff (t) (g : BoundaryGauges) :
    traceGaugeAction.act g (referenceTrace t) = referenceTrace t ↔
    ∃ k, Commute (DiagonalTorus.gauge t.diag) k ∧ ∀ y, g y = parallelGauge t k y := by
  rw [stabilizer_iff_twrap]
  constructor
  · rintro ⟨k, h⟩
    have h0 : g 0 = k := by simpa [axialTransport_zero] using h 0
    have hc : Commute (DiagonalTorus.gauge t.diag) k := by
      apply mul_inv_eq_iff_eq_mul.mp
      simpa only [wrap_one, Pi.one_apply, axialTransport_one, h0] using (h 1).symm
    refine ⟨k, hc, fun y => ?_⟩
    rw [← torusQuotient_torusLog y, parallelGauge_twrap hc]
    exact h _
  · rintro ⟨k, hc, h⟩
    exact ⟨k, fun x => (h _).trans (parallelGauge_twrap hc x)⟩

public lemma parallelInclusion_act_reference (t) (k) : traceGaugeAction.act
    (parallelInclusion t k) (referenceTrace t) = referenceTrace t :=
  (stabilizer_reference_iff ..).mpr ⟨k.val, t.comm_cen k.val_mem, parallelInclusion_eval t k⟩

public lemma torusInclusion_act_reference (t) (k) : traceGaugeAction.act (torusInclusion k)
    (referenceTrace t) = referenceTrace t := by
  rw [← parallelInclusion_incl t, parallelInclusion_act_reference]

/-! ## Identity component restriction -/

lemma in_Cen (t : TorusAngles) {g : BoundaryGauges} (hg : g ∈ connectedComponent 1)
    {k : GaugeGroup} (hc : Commute (DiagonalTorus.gauge t.diag) k) (h : ∀ y, g y = parallelGauge t k y) :
    k ∈ Centralizer t.roots := by
  let ev : BoundaryGauges →* Tor3 → GaugeGroup :=
    { toFun := fun g y => g y
      map_mul' := fun _ _ => rfl
      map_one' := rfl }
  let r (s : ℝ) : Tor3 := torusQuotient (fun _ => s)
  have hr : Continuous r := continuous_torusQuotient.comp (continuous_pi fun _ => continuous_id)
  have hab : r 0 = r 1 := torusQuotient_zero.trans wrap_one.symm
  let p (s : ℝ) := DiagonalTorus.lift ((s • t).diag)
  have hp : Continuous p := by unfold p; fun_prop
  have e (s) : ev g (r s) = GaugeGroup.proj0 (p s) * k * (GaugeGroup.proj0 (p s))⁻¹ :=
    (h _).trans (parallelGauge_twrap hc (fun _ => s))
  obtain ⟨K, proj, comm⟩ := loop_lift_commutes ev GaugeTrace.continuous_apply
    GaugeGroup.proj0 GaugeGroup.proj0_cover hg r hr 0 1 hab k p hp (by simp [p, TorusAngles.diag_zero]) e
  rw [← proj, ← TorusAngles.comm_proj]
  simpa only [p, one_smul] using comm

public lemma range_parallelInclusion_iff (t) (g : BoundaryGauges) :
    g ∈ Set.range (parallelInclusion t) ↔
    traceGaugeAction.act g (referenceTrace t) = referenceTrace t ∧ g ∈ connectedComponent 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨parallelInclusion_act_reference t k, range_in_cc (parallelInclusion t).smooth.continuous 1 (map_one _) k⟩
  · rintro ⟨e, hg⟩
    obtain ⟨k, hc, h⟩ := (stabilizer_reference_iff t g).mp e
    refine ⟨CentralizerGroup.mk k (in_Cen t hg hc h), GaugeTrace.ext fun y => ?_⟩
    rw [parallelInclusion_eval, CentralizerGroup.val_mk, h]

/-! ## Infinitesimal stabilizer -/

public lemma parallelInclusion_range_dLie (t) :
    (parallelInclusion t).dLie.range = (traceGaugeAction.velocity (referenceTrace t)).ker := by
  have he := ((parallelInclusion t).smooth.continuous.isClosedEmbedding (parallelInclusion_injective t)).isEmbedding
  refine Submodule.ext fun ξ => ?_
  change _ ↔ traceGaugeAction.velocity (referenceTrace t) ξ = 0
  rw [mem_range_dLie_iff _ he.isInducing, traceGaugeAction.velocity_eq_zero_iff]
  refine forall_congr' fun s => ?_
  rw [range_parallelInclusion_iff, and_iff_left]
  exact range_in_cc (Lie.smooth_exp BoundaryGauges).continuous 0 (Lie.exp_zero BoundaryGauges) _

end Yamabe.TorusCap

end
end OAI
