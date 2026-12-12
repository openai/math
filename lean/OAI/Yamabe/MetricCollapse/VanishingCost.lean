module

public import OAI.Yamabe.MetricCollapse.SmoothMetrics
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.MetricCollapse.ScalarBounds
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Gram.Gram
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution

/-!
On a compact region of active collapse, exponential decay of the volume density dominates
polynomial growth of the squared scalar curvature.
-/

namespace OAI

set_option maxSynthPendingDepth 8

namespace Yamabe.MetricCollapse

open Manifolds Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances

section

/-! ## Auxiliary estimates -/

open Module Set
variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Determinant convergence with one column taxed by an extra factor `w`. -/
private theorem exists_limit_weighted_det {l : Filter I} {w : I → ℝ} {d x : E} (hd : d ≠ 0)
    {f : I → E →L[ℝ] E} {f₀ : E →L[ℝ] E}
    (hf : Tendsto f l (𝓝 f₀)) (hfd : Tendsto (fun i => w i • f i d) l (𝓝 x)) :
    ∃ y, Tendsto (fun i => w i * (f i).det) l (𝓝 y) := by
  classical
  -- Choose a basis including d.
  have hl : LinearIndepOn ℝ id {d} := (linearIndepOn_singleton_iff ℝ).mpr hd
  let b := Basis.extend hl
  let j : hl.extend (subset_univ _) := ⟨d, hl.subset_extend _ (mem_singleton _)⟩
  let := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  have hj : b j = d := Basis.extend_apply_self ..
  -- Apply determinant continuity to the rescaled columns.
  have hc : Continuous b.det :=
    b.toMatrixEquiv.toLinearMap.continuous_of_finiteDimensional.matrix_det
  have hcol : Tendsto (fun i => (f i).toLinearMap ∘ b) l (𝓝 (f₀ ∘ b)) :=
    tendsto_pi_nhds.mpr fun _ => hf.eval_const _
  refine ⟨_, ((hc.tendsto _).comp (hcol.update j hfd)).congr (fun i => ?_)⟩
  dsimp only [Function.comp_apply]
  rw [b.det.map_update_smul,
    Function.update_eq_self_iff.mpr (by rw [Function.comp_apply, hj]; rfl),
    b.det_comp, b.det_self, mul_one]
  rfl

private theorem tendsto_polynomial_div_exp {l : Filter I} {n b : I → ℝ} {c : ℝ}
    (hn : Tendsto n l atTop) (hb : Tendsto b l (𝓝 c)) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun i => (1 + n i) ^ k / Real.exp (n i * b i)) l (𝓝 0) := by
  have hm : Tendsto (fun i => 1 + n i) l atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hn
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (hm.atTop_mul_pos hc hb)).mul (hb.rexp.div (hb.pow k) (pow_ne_zero _ hc.ne'))
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [hb.eventually (lt_mem_nhds hc)] with i hi
  dsimp
  rw [mul_pow, Real.exp_neg, add_mul, one_mul, Real.exp_add]
  field_simp

/-- One exponentially decaying column ⇒ determinant vanishes to all orders. -/
private theorem tendsto_polynomial_mul_abs_det {l : Filter I} {n b : I → ℝ} {c : ℝ}
    (hn : Tendsto n l atTop) (hb : Tendsto b l (𝓝 c)) (hc : 0 < c)
    {d x : E} (hd : d ≠ 0) {f : I → E →L[ℝ] E} {f₀ : E →L[ℝ] E}
    (hf : Tendsto (fun i => (1 + n i)⁻¹ • f i) l (𝓝 f₀))
    (hfd : Tendsto (fun i => ((1 + n i)⁻¹ * Real.exp (n i * b i)) • f i d) l (𝓝 x))
    (k : ℕ) :
    Tendsto (fun i => (1 + n i) ^ k * |(f i).det|) l (𝓝 0) := by
  simp_rw [mul_comm ((1 + n _)⁻¹), mul_smul] at hfd
  obtain ⟨y, hy⟩ := exists_limit_weighted_det hd hf (w := fun i => Real.exp (n i * b i)) hfd
  have h := ((tendsto_polynomial_div_exp hn hb hc (k + finrank ℝ E)).mul hy).abs
  rw [zero_mul, abs_zero] at h
  apply h.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  rw [← abs_of_pos (show 0 < (1 + n i) ^ k from by positivity), ← abs_mul]
  congr 1
  unfold ContinuousLinearMap.det
  rw [pow_add, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, inv_pow]
  field_simp

/-- Pass a uniform zero limit through the integral on a finite-measure set. -/
private theorem tendsto_setIntegral_zero {X : Type} [MeasurableSpace X] {K : Set X} {μ : Measure X}
    (hμ : μ K < ⊤) {f : I × X → ℝ} {l : Filter I}
    (hf : Tendsto f (l ×ˢ 𝓟 K) (𝓝 0)) :
    Tendsto (fun i => ∫ x in K, f (i, x) ∂μ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : Tendsto (fun δ => δ * μ.real K) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (μ.real K)
  obtain ⟨δ, hδε, hδ⟩ := ((h.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_prod_principal_iff.mp (Metric.tendsto_nhds.mp hf δ hδ)] with i hi
  rw [dist_zero_right]
  exact lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hμ (by
    intro x hx; simpa only [dist_zero_right] using (hi x hx).le)) hδε

end

variable {I : Type} {l : Ultrafilter I} {n : I → ℕ}

/-! ## Local estimates -/

section Local
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : FamilyField E} {x : E} {V : Submodule ℝ E}

-- Extract one growing direction, dominated by the total cometric.
private theorem LocalDecomposition.exists_active_direction {p : Prop}
    (h : LocalDecomposition V s x p) (hp : p) :
    ∃ (v : E) (a b : E → ℝ), v ≠ 0 ∧ ContinuousAt a x ∧ 0 < a x ∧
      ContinuousAt b x ∧ 0 < b x ∧
      ∀ᶠ z in 𝓝 x, ∀ N (u : E →L[ℝ] ℝ),
        u (CometricFamily.exponentialTerm v (a z) (b z) N 1 u) ≤ u (s z N 1 u) := by
  induction h with
  | backgroundTerm => cases hp
  | exponentialTerm _ sa sb _ _ pa _ hot =>
    exact ⟨_, _, _, (hot hp).1, sa.continuousAt, pa, sb.continuousAt, (hot hp).2,
      .of_forall fun _ _ _ => le_rfl⟩
  | add h k ih ik =>
    rcases hp with hp | hp
    · obtain ⟨v, a, b, hv, ca, pa, cb, pb, he⟩ := ih hp
      refine ⟨v, a, b, hv, ca, pa, cb, pb, ?_⟩
      filter_upwards [he, k.eventually] with _ hle ht N u
      simp only [Pi.add_apply, add_apply, map_add]
      exact (hle N u).trans (le_add_of_nonneg_right ((ht.positiveSemidefinite N zero_le_one).nonneg u))
    · obtain ⟨v, a, b, hv, ca, pa, cb, pb, he⟩ := ik hp
      refine ⟨v, a, b, hv, ca, pa, cb, pb, ?_⟩
      filter_upwards [he, h.eventually] with _ hle ht N u
      simp only [Pi.add_apply, add_apply, map_add]
      exact (hle N u).trans (le_add_of_nonneg_left ((ht.positiveSemidefinite N zero_le_one).nonneg u))
  | transfer _ eq pq ih =>
    obtain ⟨v, a, b, hv, ca, pa, cb, pb, he⟩ := ih (pq hp)
    refine ⟨v, a, b, hv, ca, pa, cb, pb, ?_⟩
    filter_upwards [he, eq] with _ hle eq'
    rwa [eq']

variable [FiniteDimensional ℝ E]

private theorem relativeDensity_eq_abs_det {g g' : Gram E} {L : E →L[ℝ] E}
    (hi : IsGramIso g' g L) (hg : IsGram g) :
    g'.relativeDensity g = |L.det| := by
  have he : g' = g.pull L := by
    ext
    exact (hi.map ..).symm
  have hB := Density.someFrame_bijective (E := E) rfl
  let e := Density.frameEquiv _ hB
  let A := e.symm.toContinuousLinearMap ∘L L ∘L e.toContinuousLinearMap
  have eq : L ∘L Density.someFrame E (Module.finrank ℝ E) =
      Density.someFrame E _ ∘L A := by
    ext z
    exact (e.apply_symm_apply (L (e z))).symm
  have hd : A.det = L.det := LinearMap.det_conj L.toLinearMap e.symm.toLinearEquiv
  rw [he, Gram.relativeDensity_eq _ _ hB, Gram.density_pull, eq, Gram.density_comp,
    mul_div_cancel_right₀ _ (hg.density_pos hB.injective).ne', hd]

variable {y : I → E}

private theorem tendsto_weighted_relativeDensity
    {p q : I → Gram E} {g : Gram E} {A : I → E →L[ℝ] E} {c : I → ℝ}
    (hg : IsGram g)
    (hp : ∀ᶠ i in (l : Filter I), IsGramIso (p i) g (A i))
    (hd : Tendsto (fun i => c i * |(A i).det|) l (𝓝 0))
    (hq : Tendsto q l (𝓝 g)) :
    Tendsto (fun i => c i * (p i).relativeDensity (q i)) l (𝓝 0) := by
  have hr := (g.continuousAt_relativeDensity hg).tendsto.comp
    ((tendsto_const_nhds (x := g)).prodMk_nhds hq)
  simp only [Function.comp_def] at hr
  have h := hd.mul hr
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [hp] with i hi
  rw [← relativeDensity_eq_abs_det hi hg, mul_assoc, hg.rel_mul]

/-- Density, relative to the metric with parameter zero, goes to zero faster
than any inverse power. -/
private theorem tendsto_polynomial_mul_density (hs : LocalDecomposition V s x True)
    (hh : InitiallyPositive (s x))
    (hy : Tendsto y l (𝓝 x)) (hn : Tendsto n l atTop) (k : ℕ) :
    Tendsto (fun i => (1 + (n i : ℝ)) ^ k * (s.metric (n i)).relativeDensity (s.metric 0) (y i)) l
      (𝓝 0) := by
  let g := s.metric 0 x
  have hg : IsGram g := hh.pos_zero.metric
  obtain ⟨F⟩ := hs.exists_frame hh n hy hg
  obtain ⟨v, a, b, hv, ca, pa, cb, pb, he⟩ := hs.exists_active_direction trivial
  obtain ⟨_, lim⟩ := F.converges_rescaled_frame
  obtain ⟨_, lim'⟩ := F.converges_exponential_direction v (ca.tendsto.comp hy) pa (b := b ∘ y)
    ((hy.eventually he).mono fun i h => h (n i))
  have hd := tendsto_polynomial_mul_abs_det (tendsto_natCast_atTop_atTop.comp hn)
    (cb.tendsto.comp hy) pb hv lim lim' k
  have hc : ContinuousAt (s.metric 0) x :=
    (hh.pos_zero.contDiffAt_metric (n := 0)).continuousAt.tendsto.comp
      (hs.smoothAt 0 1).continuousAt
  unfold Riemannian.relativeDensity
  exact tendsto_weighted_relativeDensity (p := fun i => s.metric (n i) (y i)) (q := fun i => s.metric 0 (y i))
    hg F.iso hd (hc.tendsto.comp hy)

private theorem tendsto_scalarCostDensity (hs : LocalDecomposition V s x True)
    (hh : InitiallyPositive (s x))
    (hy : Tendsto y l (𝓝 x)) (hn : Tendsto n l atTop) :
    Tendsto (fun i => (s.metric (n i)).relativeDensity (s.metric 0) (y i) *
      (s.metric (n i)).scalar (y i) ^ 2) l (𝓝 0) := by
  obtain ⟨_, ha⟩ := hs.scalar_limit hh hy n
  have h := (tendsto_polynomial_mul_density hs hh hy hn 12).mul (ha.pow 2)
  rw [zero_mul] at h
  refine h.congr fun i => ?_
  unfold rate
  field_simp

end Local

/-! ## Manifold version and integral -/

section Transfer

variable {X E : Type}
  [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
  {s : FamilyField X}

private theorem scalar_pull {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hs : RegularFamily s) {f : F → X} {z : F} (hf : LocalDiffeomorphismAt ⊤ f z) (N : ℕ) :
    ((s.pull f).metric N).scalar z = (s.metric N).scalar (f z) :=
  (Riemannian.scalar_congr (s.metric_pull_eventually hf N)).trans
    (Riemannian.scalar_pull (hf.smoothAt.of_le le_top) (isInvertible_differential hf) ((hs.regular_metric N (f z)).of_le le_top))

private theorem tendsto_scalarCostDensity_of_chart {y : I → X} {x : X} (hs : RegularFamily s)
    (hot : DecomposableAt s x True)
    (hy : Tendsto y l (𝓝 x)) (hn : Tendsto n l atTop) :
    Tendsto (fun i => (s.metric (n i)).relativeDensity (s.metric 0) (y i) *
      (s.metric (n i)).scalar (y i) ^ 2) l (𝓝 0) := by
  obtain ⟨F, _, _, _, f, z, V, rfl, ⟨g, hf⟩, ht⟩ := hot
  have hz := hf.inv_tendsto.comp hy
  apply (tendsto_scalarCostDensity ht ((FamilyField.initiallyPositive_pull_iff hf.localDiffeomorphismAt).mpr (hs.initiallyPositive _)) hz hn).congr'
  filter_upwards [hz.eventually hf.localDiffeomorphismAt.eventually, hy.eventually hf.right] with i hl he
  have hr :
      ((s.pull f).metric (n i)).relativeDensity ((s.pull f).metric 0) ((g ∘ y) i) =
      (s.metric (n i)).relativeDensity (s.metric 0) (f ((g ∘ y) i)) := by
    unfold Riemannian.relativeDensity
    rw [s.metric_pull hl, s.metric_pull hl]
    exact Gram.relativeDensity_pull _ _ (isInvertible_differential hl).bijective
  rw [scalar_pull hs hl, hr, Function.comp_apply, he]

end Transfer

venues X E

/-- Scalar cost on a compact subset of the region of active collapse tends to zero. -/
public theorem RegularFamily.tendsto_integral_scalar_sq {s : FamilyField X}
    (hs : RegularFamily s) {K : Set X} (hK : IsCompact K)
    (hot : ∀ x ∈ K, DecomposableAt s x True) :
    Tendsto (fun N => ∫ x in K, (s.metric N).scalar x ^ 2 ∂(s.metric N).volumeMeasure) atTop
      (𝓝 0) := by
  let : IsLocallyFiniteMeasure (s.metric 0).volumeMeasure := (hs.regular_metric 0).isLocallyFiniteMeasure
  let f (p : ℕ × X) :=
    (s.metric p.1).relativeDensity (s.metric 0) p.2 * (s.metric p.1).scalar p.2 ^ 2
  have ht : Tendsto f (atTop ×ˢ 𝓟 K) (𝓝 0) := by
    refine (tendsto_iff_ultrafilter ..).mpr fun l hl => ?_
    obtain ⟨x, hx, h⟩ := hK.ultrafilter_le_nhds (l.map Prod.snd)
      (tendsto_snd.mono_left hl)
    exact tendsto_scalarCostDensity_of_chart (y := Prod.snd) hs (hot x hx) h (tendsto_fst.mono_left hl)
  refine (tendsto_setIntegral_zero (μ := (s.metric 0).volumeMeasure) hK.measure_lt_top ht).congr fun N => ?_
  have hi := (Riemannian.cov_relativeDensity hK.measurableSet (hs.regular_metric 0).smoothFiberMetricOn (hs.regular_metric N).smoothFiberMetricOn).integral_image
    (fun x => (s.metric N).scalar x ^ 2)
  rw [Set.image_id] at hi
  exact hi.symm

end Yamabe.MetricCollapse

end OAI
