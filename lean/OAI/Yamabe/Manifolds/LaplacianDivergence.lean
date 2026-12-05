module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
import OAI.Yamabe.Manifolds.LaplacianEuclideanIntegral
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.LaplacianLocality
import OAI.Yamabe.Manifolds.LaplacianPullback
import OAI.Yamabe.Manifolds.LaplacianRegularity
import OAI.Yamabe.Manifolds.Thickness
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.SmoothOn.Lipschitz
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
import OAI.Yamabe.Manifolds.Gram.Gram
import OAI.Yamabe.Manifolds.Density.UnitFrame
import OAI.Yamabe.Manifolds.Density.MetricMeasure

namespace OAI

/-!
# Vanishing of divergence integral

In a chart, multiplying a vector field by the volume density changes
its covariant divergence into an ordinary divergence (metric compatibility,
zero torsion). Thus the manifold statement for fields supported within a
chart reduces by change of variables to the ordinary Euclidean statement,
proved in the helper module via Rademacher. Globalize by partition of unity.
-/

namespace Yamabe.Manifolds.DivergenceIntegral

open Set Function Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## In a normed space -/

section Normed

variable {n : ℕ} {e : (Fin n → ℝ) →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
lemma density_change (he : Bijective e) (g : Gram E) (A : E →L[ℝ] E) (h : Gram E)
    (heq : ∀ v w, h v w = g (A v) (A w)) :
    h.density e = |LinearMap.det A.toLinearMap| * g.density e := by
  let p := Density.frameEquiv e he
  let B := p.symm.toContinuousLinearMap ∘L A ∘L e
  have hd : B.det = LinearMap.det A.toLinearMap :=
    LinearMap.det_conj _ p.symm.toLinearEquiv
  have hx : h = g.pull A := by ext; exact heq _ _
  have hc : A.comp e = e.comp B :=
    ContinuousLinearMap.ext fun _ => (p.apply_symm_apply _).symm
  rw [hx, Gram.density_pull, hc, Gram.density_comp, hd]

variable {s : Set E} {x : E} {g : Riemannian E} {Y : E → E}

omit [FiniteDimensional ℝ E] in
lemma smoothWithin_g (hg : g.SmoothMetricWithin 1 s x) : SmoothWithin 1 g s x := by
  have h := hg.1
  rw [tangentBundle_self] at h
  exact h

omit [FiniteDimensional ℝ E] in
lemma density_regular (he : Bijective e) (hg : g.SmoothMetricWithin 1 s x) :
    SmoothAt 1 (fun h : Gram E => h.density e) (g x) :=
  SmoothAt.of_contDiffAt
    ((Gram.contDiffAt_density _ _ hg.isGram he.injective).comp _ (f := fun p => (p, e))
      (contDiffAt_id.prodMk contDiffAt_const))
    (by simp)

lemma density_divergence (he : Bijective e) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : g.SmoothMetricWithin 1 s x) (hY : SmoothWithin 1 Y s x) :
    (g x).density e * divergenceWithin g Y s x =
      LinearMap.trace ℝ E (fderivWithin ℝ ((fun y => (g y).density e) • Y) s x) := by
  refine divergence_density (uniqueDiffOnLeaves_selfModel.mp hs x hx)
    ((smoothWithin_g hg).contDiffWithinAt.differentiableWithinAt (by decide))
    (hY.contDiffWithinAt.differentiableWithinAt (by decide))
    ((density_regular he hg).contDiffAt.differentiableAt (by decide))
    (density_change he (g x)) (g.leviCivitaWithin s x (Y x)) ((tangentBundle E).covariantDerivativeWithin (g.leviCivitaWithin s) Y s x) ?_ ?_
  · rw [← diffWithin_selfModel]
    exact hg.diffWithin_metric hx hs _
  · intro v
    rw [Bundle.covariantDerivativeWithin, tangentBundle_self]
    change (diffWithin Y s x + _ : E →L[ℝ] E) v = _
    rw [diffWithin_selfModel, add_apply,
      ContinuousLinearMap.flip_apply]
    congr 1
    exact hg.leviCivitaWithin_symm hx hs _ _

lemma normed [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (he : Bijective e) (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s)
    (hg : g.SmoothMetricOn 1 s) (hY : (tangentBundle E).SmoothSectionOn 1 Y s)
    (hb : s ∩ support Y ⊆ interior s)
    {k : Set E} (hk : IsCompact k) (hks : k ⊆ s) (hc : s ∩ support Y ⊆ k) :
    ∫ x in s, (g x).density e * divergenceWithin g Y s x ∂μ = 0 := by
  let ρ (x : E) := (g x).density e
  rw [tangentBundle_self] at hY
  change SmoothOn 1 Y s at hY
  have hρ : SmoothOn 1 ρ s :=
    fun x hx => (density_regular he (hg x hx)).comp_smoothWithin (smoothWithin_g (hg x hx))
  have hsub : s ∩ support (ρ • Y) ⊆ s ∩ support Y :=
    inter_subset_inter_right _ (support_smul_subset_right ..)
  rw [← setIntegral_trace_eq_zero μ hm (uniqueDiffOnLeaves_selfModel.mp hs)
    (hρ.smul hY).locallyLipschitzOn (hsub.trans hb) hk hks (hsub.trans hc)]
  exact setIntegral_congr_fun hm fun x hx => density_divergence he hx hs (hg x hx) (hY x hx)

end Normed

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E]
  [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {g : Riemannian X} {Y Z : X → E}

/-! ## Localization -/

lemma image [MeasurableSpace E] [BorelSpace E]
    (hg : g.SmoothMetric 1) (hY : (tangentBundle X).SmoothSection 1 Y)
    {s : Set E} (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s)
    {f : E → X} (hf : SmoothOn 2 f s) (hi : InjOn f s)
    (hd : ∀ x ∈ s, (diffWithin f s x).IsInvertible)
    (hb : s ∩ support (Y ∘ f) ⊆ interior s)
    {k : Set E} (hk : IsCompact k) (hks : k ⊆ s) (hc : s ∩ support (Y ∘ f) ⊆ k) :
    ∫ x in f '' s, divergence g Y x ∂g.volumeMeasure = 0 := by
  let g' := Riemannian.pullWithin f s g
  let Y' (x : E) := (diffWithin f s x).inverse (Y (f x))
  have niso : ∀ x ∈ s, IsGramIso (g' x) (g (f x)) (diffWithin f s x) :=
    fun _ hx => ⟨hd _ hx, fun _ _ => rfl⟩
  have hf₁ : SmoothOn 1 f s := hf.of_le (by decide)
  have hg' : g'.SmoothMetricOn 1 s := by
    intro x hx
    exact (hg _).pullWithin hx hs (hf _ hx) (.of_forall fun _ => mem_univ _) (hd _ hx).injective
  have hY' : (tangentBundle E).SmoothSectionOn 1 Y' s := by
    intro x hx
    have hdf : ((tangentBundle E).hom ((tangentBundle X).pull f)).SmoothSectionWithin 1 (diffWithin f s) s x :=
      (hf x hx).smoothSectionWithin_diffWithin le_rfl hx hs
    exact (hdf.clm_inverse (hd _ hx)).clm_apply ((hY _).pull_smoothWithin (hf₁ x hx))
  have hsub : s ∩ support Y' ⊆ s ∩ support (Y ∘ f) := by
    refine inter_subset_inter_right _ fun x hx (he : Y (f x) = 0) => hx ?_
    simp [Y', he]
  have hdiv : ∀ x ∈ s, divergenceWithin g' Y' s x = divergence g Y (f x) := by
    intro x hx
    exact divergenceWithin_pull hs hx uniqueDiffOnLeaves_univ (hf x hx)
      (.of_forall fun _ => mem_univ _) (hg _)
      (eventually_mem_nhdsWithin.mono niso) (hg' x hx) (hY _)
  let b := Module.finBasis ℝ E
  let e := Density.ofCol b
  have he : Density.UnitFrame b.addHaar e := .addHaar _
  have hv : ChangeOfVariables b.addHaar g.volumeMeasure f s (fun x => (g' x).density e) := by
    change ChangeOfVariables _ _ _ _ (fun x => (g (f x)).density ((diffWithin f s x).comp e))
    exact Riemannian.cov_unitFrame rfl hs hm hf₁ hi he hg.smoothFiberMetricOn
  rw [hv.integral_image, ← normed b.addHaar he.bijective hs hm hg' hY'
    (hsub.trans hb) hk hks (hsub.trans hc)]
  exact setIntegral_congr_fun hm fun x hx => by rw [hdiv x hx, smul_eq_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [BorelSpace X] [T2Space X] in
lemma leafTarget_meas [MeasurableSpace E] [BorelSpace E] (x : X) : MeasurableSet (leafTarget x) := by
  rw [leafTarget, leafSet_plain, inter_univ]
  have := (isOpen_chartSource x).locallyCompactSpace
  have h : IsSigmaCompact (chartSource x) :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨k, hk, he⟩ := h.image_of_continuousOn (continuousOn_coord x)
  rw [← he]
  exact MeasurableSet.iUnion fun i => (hk i).measurableSet

omit [Unparameterized X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [FiniteDimensional ℝ E] in
lemma support_div (g : Riemannian X) (Y : X → E) : support (divergence g Y) ⊆ tsupport Y := by
  intro x hx
  by_contra h
  have he := notMem_tsupport_iff_eventuallyEq.mp h
  apply hx
  exact (divergence_congr (g := g) .rfl he).trans divergence_zero

lemma single (hg : g.SmoothMetric 1)
    (hY : (tangentBundle X).SmoothSection 1 Y) (hYc : HasCompactSupport Y)
    (hzero : ∀ x, ¬ Inside x → Y x = 0)
    (x : X) (hs : tsupport Y ⊆ chartSource x) :
    ∫ y, divergence g Y y ∂g.volumeMeasure = 0 := by
  have maps : MapsTo (coord x) (tsupport Y) (leafTarget x) :=
    fun _ hy => ⟨_, ⟨hs hy, Unparameterized.leaf _ _⟩, rfl⟩
  have hi : tsupport Y ⊆ inverseCoord x '' leafTarget x :=
    fun _ hy => ⟨_, maps hy, inverseCoord_coord_plain (hs hy)⟩
  have h0 : ∀ y ∉ inverseCoord x '' leafTarget x, divergence g Y y = 0 :=
    fun y hy => not_ne_iff.mp fun hd => hy (hi (support_div g Y hd))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  borelize E
  have hj : LeftInvOn (coord x) (inverseCoord x) (leafTarget x) := fun _ => coord_inverseCoord
  refine image hg hY (uniqueDiffOnLeaves_leafTarget x) (leafTarget_meas x) (smoothOn_inverseCoord x) hj.injOn ?_ ?_
    (hYc.image_of_continuousOn ((continuousOn_coord x).mono hs)) maps.image_subset ?_
  · rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
    exact ⟨_, coe_coordDiff_symm_plain hy⟩
  · rintro z ⟨hz, hz'⟩
    have hii : Inside (inverseCoord x z) := by
      by_contra h
      exact hz' (hzero _ h)
    rw [inside_iff_plain (mapsTo_inverseCoord x hz).1, coord_inverseCoord hz] at hii
    exact mem_interior_iff_mem_nhds.mpr hii
  · rintro z ⟨hz, hz'⟩
    exact ⟨_, subset_tsupport Y hz', coord_inverseCoord hz⟩

/-! ## Globalization -/

def Vanishes (g : Riemannian X) (Y : X → E) : Prop :=
  (tangentBundle X).SmoothSection 1 Y ∧ HasCompactSupport Y ∧ ∫ x, divergence g Y x ∂g.volumeMeasure = 0

omit [Unparameterized X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [FiniteDimensional ℝ E] [RegularModel X ⊤] in
lemma Vanishes.zero (g : Riemannian X) : Vanishes g 0 := by
  have : divergence g 0 = 0 := funext fun _ => divergence_zero
  refine ⟨Bundle.smoothSection_zero, HasCompactSupport.zero, ?_⟩
  simp [this]

lemma Vanishes.integrable (hY : Vanishes g Y) (hg : g.SmoothMetric 1) :
    Integrable (divergence g Y) g.volumeMeasure := by
  have : IsLocallyFiniteMeasure g.volumeMeasure := hg.isLocallyFiniteMeasure
  have : Smooth 0 (divergence g Y) := fun x =>
    Bundle.SmoothSectionWithin.divergence (n := 0) uniqueDiffOnLeaves_univ (mem_univ _) (hg x) (hY.1 x)
  exact this.continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact hY.2.1 (support_div g Y))

lemma Vanishes.add (hg : g.SmoothMetric 1) (hY : Vanishes g Y) (hZ : Vanishes g Z) :
    Vanishes g (Y + Z) := by
  refine ⟨hY.1.add hZ.1, hY.2.1.add hZ.2.1, ?_⟩
  have : divergence g (Y + Z) = divergence g Y + divergence g Z :=
    funext fun x => divergence_add (hY.1 x) (hZ.1 x)
  rw [this, integral_add' (hY.integrable hg) (hZ.integrable hg), hY.2.2, hZ.2.2, add_zero]

public theorem conclude (hg : g.SmoothMetric 1)
    (hY : (tangentBundle X).SmoothSection 1 Y) (hYc : HasCompactSupport Y)
    (hzero : ∀ x, ¬ Inside x → Y x = 0) :
    ∫ x, divergence g Y x ∂g.volumeMeasure = 0 := by
  obtain ⟨p, hp, hsub⟩ := partitionOfUnity 1 (chartSource (X := X)) fun x => ⟨x, chartSource_mem x⟩
  have hf := p.locallyFinite.finite_nonempty_inter_compact hYc
  have eq : Y = ∑ i ∈ hf.toFinset, (p i : X → ℝ) • Y := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply', ← Finset.sum_smul]
    by_cases hx : Y x = 0
    · simp [hx]
    · rw [← finsum_eq_sum_of_support_subset, p.sum_eq_one (mem_univ x), one_smul]
      exact fun i hi => hf.mem_toFinset.mpr ⟨x, hi, subset_tsupport _ hx⟩
  suffices Vanishes g Y from this.2.2
  rw [eq]
  refine Finset.sum_induction _ _ (fun _ _ => Vanishes.add hg) (.zero _) fun i _ => ?_
  have hm := hY.smul (hp i)
  have hc := hYc.smul_left (f := (p i : X → ℝ))
  refine ⟨hm, hc, single hg hm hc (fun x hx => ?_) i
    ((tsupport_smul_subset_left (p i) Y).trans (hsub i))⟩
  rw [Pi.smul_apply', hzero x hx, smul_zero]

end Yamabe.Manifolds.DivergenceIntegral

end OAI

namespace OAI

/-!
# Vanishing of the integral of a divergence

No orientation needed. The proof uses a partition of unity,
the local coordinate formula and a zero extension argument (the set of
boundary points need not have zero volume).
-/

namespace Yamabe.Manifolds

open MeasureTheory
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]

/-- The divergence of a compactly supported vector field integrates to zero,
provided the field vanishes on the boundary. -/
public theorem integral_divergence_eq_zero {g : Riemannian X} (hg : Riemannian.SmoothMetric 1 g)
    {Y : X → E} (hY : (tangentBundle X).SmoothSection 1 Y) (hYc : HasCompactSupport Y)
    (hzero : ∀ x, ¬ Inside x → Y x = 0) :
    ∫ x, divergence g Y x ∂g.volumeMeasure = 0 :=
  DivergenceIntegral.conclude hg hY hYc hzero

end Yamabe.Manifolds

end OAI
