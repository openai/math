module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Dissections
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ChartLifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.LipschitzGluing

/-!
# Transfer among dissections

Backing for regular cuts of *Arithmetic estimates* §C7. Smooth transition maps between faces,
covering a.e. Change of variables. Transfer of Lipschitz bounds.

Related prior work in particular:
* Geo.Analytic.Normalization, branchwise variables change and degree;
* PeriodRelations.Four, variables change on semialgebraic pieces;
* MetricMesh.Patch, for the open charts of a mesh presentation;
* Shared.AnalyticSard and OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian for similar Mathlib IFT uses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter MeasureTheory Set MetricMesh Topology
open scoped ContDiff

variable {ι κ : Type}

namespace Diff
variable (D : Diff ι κ)

lemma source_sub (i j) : (D.e i j).source ⊆ patch :=
  ((D.source i).sub j).trans interior_subset

lemma target_sub (i j) : (D.e i j).target ⊆ patch :=
  ((D.target j).sub i).trans interior_subset

lemma diff (i j) {z} (hz : z ∈ (D.e i j).source) :
    ContDiffAt ℝ ∞ (D.e i j) z :=
  (D.smooth i j).contDiffAt ((D.e i j).open_source.mem_nhds hz)

end Diff

lemma Divides.integral [Finite ι] {U : ι → Set ℂ} (h : Divides U)
    (hm : ∀ i, MeasurableSet (U i)) {f : ℂ → ℝ} (hf : IntegrableOn f patch) :
    (∫ z in patch, f z) = ∑' i, ∫ z in U i, f z := by
  have hs : (⋃ i, U i) ⊆ patch := iUnion_subset fun i => (h.sub i).trans interior_subset
  refine (setIntegral_congr_set ?_).trans (integral_iUnion hm h.disjoint (hf.mono_set hs))
  filter_upwards [(ae_restrict_iff' isClosed_patch.measurableSet).mp h.cover] with z hz
  exact propext ⟨fun hz' => mem_iUnion.mpr (hz hz'), fun h => hs h⟩

section
variable {D : Diff ι κ} {f : ι → ℂ → ℝ} {g : κ → ℂ → ℝ}

/-- Change of variables in total integrals. -/
theorem Diff.Compat.integral_eq [Finite ι] [Finite κ] (h : D.Compat f g)
    (hf : ∀ i, IntegrableOn (f i) patch) (hg : ∀ j, IntegrableOn (g j) patch) :
    (∑' i, ∫ z in patch, f i z) = ∑' j, ∫ z in patch, g j z := by
  rw [tsum_congr (fun i => (D.source i).integral (fun j => (D.e i j).open_source.measurableSet)
    (hf i)), tsum_congr (fun j => (D.target j).integral
      (fun i => (D.e i j).open_target.measurableSet) (hg j)), ← Summable.of_finite.tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  exact (integral_congr_ae (h i j)).trans (integral_target_eq_integral_abs_det_fderiv_smul _
    (fun z hz => ((D.diff i j hz).differentiableAt (by simp)).hasFDerivAt) _).symm

/-- For arbitrary matching measurable restrictions on faces. -/
theorem Diff.Compat.setIntegral_eq [Finite ι] [Finite κ] (h : D.Compat f g)
    (hf : ∀ i, IntegrableOn (f i) patch) (hg : ∀ j, IntegrableOn (g j) patch)
    {s : ι → Set ℂ} {t : κ → Set ℂ} (hs : ∀ i, MeasurableSet (s i))
    (ht : ∀ j, MeasurableSet (t j))
    (he : ∀ i j, ∀ᵐ z ∂volume.restrict (D.e i j).source, z ∈ s i ↔ D.e i j z ∈ t j) :
    (∑' i, ∫ z in patch ∩ s i, f i z) = ∑' j, ∫ z in patch ∩ t j, g j z := by
  simp_rw [← setIntegral_indicator (hs _), ← setIntegral_indicator (ht _)]
  refine integral_eq (D := D) ?_ (fun i => (hf i).indicator (hs i))
    (fun j => (hg j).indicator (ht j))
  intro i j
  filter_upwards [h i j, he i j] with z hz hz'
  by_cases e : z ∈ s i
  · simpa [e, hz'.mp e] using hz
  · simp [e, mt hz'.mpr e]
end

/-- Smooth and regular at a point, sign of Jacobian determinant prescribed via `s`. -/
structure Signed (s : ℝ) (f : ℂ → ℂ) (z : ℂ) : Prop where
  smooth : ContDiffAt ℝ ∞ f z
  pos : 0 < s * (fderiv ℝ f z).det

namespace Signed
variable {s t : ℝ} {f g : ℂ → ℂ} {z : ℂ}

lemma regular (h : Signed s f z) : (fderiv ℝ f z).det ≠ 0 :=
  (mul_ne_zero_iff.mp h.pos.ne').2

lemma diff (h : Signed s f z) : DifferentiableAt ℝ f z :=
  h.smooth.differentiableAt (by simp)

lemma comp (h : Signed t g (f z)) (h' : Signed s f z) : Signed (s * t) (g ∘ f) z := by
  refine ⟨h.smooth.comp z h'.smooth, ?_⟩
  rw [fderiv_comp z h.diff h'.diff,
    show ∀ a b : ℂ →L[ℝ] ℂ, (a.comp b).det = a.det * b.det
      from fun a b => LinearMap.det_comp _ _,
    mul_comm s, mul_mul_mul_comm]
  exact mul_pos h.pos h'.pos

lemma congr (h : Signed s f z) (e : g =ᶠ[𝓝 z] f) : Signed s g z :=
  ⟨h.smooth.congr_of_eventuallyEq e, by rw [e.fderiv_eq]; exact h.pos⟩

lemma symm {e : OpenPartialHomeomorph ℂ ℂ} (hz : z ∈ e.target) (h : Signed s e (e.symm z)) :
    Signed s e.symm z := by
  let L := (fderiv ℝ e (e.symm z)).toContinuousLinearEquivOfDetNeZero h.regular
  have hd : HasFDerivAt e (L : ℂ →L[ℝ] ℂ) (e.symm z) := h.diff.hasFDerivAt
  refine ⟨e.contDiffAt_symm hz hd h.smooth, ?_⟩
  rw [(e.hasFDerivAt_symm hz hd).fderiv, L.det_coe_symm, ← div_eq_mul_inv, div_pos_iff,
    ← mul_pos_iff]
  exact h.pos

lemma chart (h : Signed s f z) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ⇑e = f ∧ z ∈ e.source := by
  have hd : HasFDerivAt f
      ((fderiv ℝ f z).toContinuousLinearEquivOfDetNeZero h.regular : ℂ →L[ℝ] ℂ) z :=
    h.diff.hasFDerivAt
  exact ⟨h.smooth.toOpenPartialHomeomorph f hd (by simp), rfl,
    h.smooth.mem_toOpenPartialHomeomorph_source hd _⟩

end Signed

variable {S : Type} [TopologicalSpace S]

/-- Like a `Plot`, for testing from an arbitrary domain. -/
structure Probe (g : S → S → ℂ) (K : Set ℂ) (s : ℝ) (p : ℂ → S) : Prop where
  continuous : ContinuousOn p K
  model : ∀ z ∈ K, ∃ f, g (p z) ∘ p =ᶠ[𝓝[K] z] f ∧ Signed s f z

variable {g : S → S → ℂ} {K K' : Set ℂ} {s t : ℝ} {a b : Bool} {p q : ℂ → S}

lemma Plot.probe (h : Plot g a p) : Probe g patch (sgn a) p := by
  refine ⟨h.continuous, fun z hz => ?_⟩
  obtain ⟨f, hf, hsm, hpos⟩ := h.model z hz
  exact ⟨f, hf, hsm, hpos⟩

/-- Smooth transition model: also works along walls. -/
lemma Probe.bridge (hp : Probe g K s p) (hq : Probe g K' t q)
    {z w} (hz : z ∈ K) (hw : w ∈ K') (he : p z = q w) :
    ∃ f, Signed (s * t) f z ∧ ∀ᶠ u : ℂ × ℂ in 𝓝 (z, w),
      u.1 ∈ K → u.2 ∈ K' → p u.1 = q u.2 → f u.1 = u.2 := by
  obtain ⟨f, hf, hf'⟩ := hp.model z hz
  obtain ⟨l, hl, hl'⟩ := hq.model w hw
  obtain ⟨e, rfl, we⟩ := hl'.chart
  rw [he] at hf
  rw [EventuallyEq, eventually_nhdsWithin_iff] at hf hl
  simp only [Function.comp_apply] at hf hl
  refine ⟨e.symm ∘ f, Signed.comp ?_ hf', ?_⟩
  · rw [← hf.self_of_nhds hz, he, hl.self_of_nhds hw]
    exact Signed.symm (e.map_source we) (by rwa [e.left_inv we])
  filter_upwards [continuousAt_fst.eventually hf, continuousAt_snd.eventually hl,
    continuousAt_snd.eventually (e.eventually_left_inverse we)]
    with u h k hi x y r
  rwa [Function.comp_apply, ← h x, r, k y]

/-- The open face, as in MetricMesh.Patch (adapted constructor). -/
def Plot.openFace (hp : Plot g a p) : OpenPartialHomeomorph ℂ S :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((injOn_iff_injective.mpr hp.interior.injective).toPartialEquiv _ _)
    (hp.continuous.mono interior_subset) hp.interior.isOpenMap isOpen_interior

lemma Plot.source (hp : Plot g a p) : hp.openFace.source = _root_.interior patch := rfl

lemma Plot.target (hp : Plot g a p) : hp.openFace.target = p '' _root_.interior patch := rfl

lemma Plot.face (hp : Plot g a p) : ⇑hp.openFace = p := rfl

lemma Probe.intoFace (hp : Probe g K s p) (hq : Plot g b q)
    {z} (hz : z ∈ K) (ht : p z ∈ hq.openFace.target) :
    ∃ f, Signed (s * sgn b) f z ∧ hq.openFace.symm ∘ p =ᶠ[𝓝[K] z] f := by
  let e := hq.openFace
  have h (x) (hx : x ∈ e.target) : e.symm x ∈ patch :=
    interior_subset (e.map_target hx)
  obtain ⟨f, hf, hf'⟩ := hp.bridge hq.probe hz (h _ ht) (e.right_inv ht).symm
  refine ⟨f, hf, ?_⟩
  have hm := hp.continuous z hz
  have h1 : Tendsto (e.symm ∘ p) (𝓝[K] z) (𝓝 (e.symm (p z))) :=
    (e.continuousAt_symm ht).tendsto.comp hm
  have hi : Tendsto id (𝓝[K] z) (𝓝 z) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [(hi.prodMk_nhds h1).eventually hf',
    hm (e.open_target.mem_nhds ht), self_mem_nhdsWithin] with x he hx hx'
  exact (he hx' (h _ hx) (e.right_inv hx).symm).symm

/-- Null subsets remain null as seen by other faces. -/
lemma Probe.image_null (hp : Probe g K s p) (hq : Plot g b q)
    {N} (hN : N ⊆ K) (hz : volume N = 0) :
    volume {w ∈ interior patch | q w ∈ p '' N} = 0 := by
  let E := N ∩ p ⁻¹' hq.openFace.target
  let F := hq.openFace.symm ∘ p
  have hd : DifferentiableOn ℝ F E := by
    intro z h
    obtain ⟨f, hf, he⟩ := hp.intoFace hq (hN h.1) h.2
    exact (hf.diff.differentiableWithinAt.congr_of_eventuallyEq_of_mem he (hN h.1)).mono
      (inter_subset_left.trans hN)
  have hi := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
    (measure_mono_null inter_subset_left hz)
  refine measure_mono_null ?_ hi
  rintro w ⟨hw, z, hz, he⟩
  exact ⟨z, ⟨hz, show p z ∈ hq.openFace.target from he.symm ▸ hq.openFace.map_source hw⟩,
    (congrArg _ he).trans (hq.openFace.left_inv hw)⟩

def Plot.trans (hp : Plot g a p) (hq : Plot g b q) : OpenPartialHomeomorph ℂ ℂ :=
  hp.openFace.trans hq.openFace.symm

lemma Plot.trans_source (hp : Plot g a p) (hq : Plot g b q) :
    (hp.trans hq).source = _root_.interior patch ∩ p ⁻¹' (q '' _root_.interior patch) := rfl

lemma Plot.trans_symm (hp : Plot g a p) (hq : Plot g b q) :
    (hp.trans hq).symm = hq.trans hp := rfl

lemma Plot.trans_eq (hp : Plot g a p) (hq : Plot g b q) :
    EqOn p (q ∘ hp.trans hq) (hp.trans hq).source :=
  fun _ hz => (hq.openFace.right_inv hz.2).symm

lemma Plot.signed (hp : Plot g a p) (hq : Plot g b q)
    {z} (hz : z ∈ (hp.trans hq).source) :
    Signed (sgn a * sgn b) (hp.trans hq) z := by
  obtain ⟨f, hf, he⟩ := hp.probe.intoFace hq (interior_subset hz.1) hz.2
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz.1)] at he
  exact hf.congr he

variable {n : ι → Bool} {m : κ → Bool} {P : ι → ℂ → S} {Q : κ → ℂ → S}

lemma Dissection.divides [Finite ι] (hp : Dissection g n P) (hq : Plot g b q) :
    Divides (fun i => (hq.trans (hp.plot i)).source) := by
  refine ⟨fun i _ hz => hz.1, fun i j h => ?_, ?_⟩
  · exact disjoint_left.mpr fun _ hz hz' => disjoint_left.mp (hp.disjoint h) hz.2 hz'.2
  rw [← Measure.restrict_congr_set interior_ae_patch,
    ae_restrict_iff' isOpen_interior.measurableSet]
  have avoid : ∀ᵐ z ∂volume, ∀ i, z ∈ interior patch → q z ∉ P i '' frontier patch := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simpa only [Classical.not_imp, not_not] using (hp.plot i).probe.image_null hq
      isClosed_patch.frontier_subset null_frontier_patch
  filter_upwards [avoid] with z hz zint
  obtain ⟨i, w, hw, he⟩ := hp.cover (q z)
  refine ⟨i, zint, w, ?_, he⟩
  by_contra nh
  exact hz i zint ⟨w, ⟨subset_closure hw, nh⟩, he⟩

/-- Two dissections determine a comparison by smooth changes of variables. -/
theorem Dissection.exists_diff [Finite ι] [Finite κ] (hp : Dissection g n P)
    (hq : Dissection g m Q) :
    ∃ D : Diff ι κ, D.Oriented n m ∧ D.Matches P Q := by
  refine ⟨{
    e i j := (hp.plot i).trans (hq.plot j)
    source i := hq.divides (hp.plot i)
    target j := hp.divides (hq.plot j)
    smooth := fun i j _ hz =>
      ((hp.plot i).signed (hq.plot j) hz).smooth.contDiffWithinAt
    regular := fun i j _ hz => ((hp.plot i).signed (hq.plot j) hz).regular
  }, ?_, ?_⟩
  · exact fun i j _ hz => ((hp.plot i).signed (hq.plot j) hz).pos
  · exact fun i j => (hp.plot i).trans_eq (hq.plot j)

open SurfaceMetric
variable {T : Type} [TopologicalSpace T] {r : T → S}

lemma deck_germ (hr : Reg r) {x y} (he : r x = r y) :
    ∃ γ : deck r, ∀ᶠ u : T × T in 𝓝 (x, y), r u.1 = r u.2 → γ.val u.1 = u.2 := by
  obtain ⟨γ, rfl⟩ := hr.transitive he
  obtain ⟨U, ho, hm, hi⟩ := hr.cover.isLocalHomeomorph.isLocallyInjective (γ.val x)
  refine ⟨γ, ?_⟩
  filter_upwards [(γ.val.continuous.comp continuous_fst).continuousAt (ho.mem_nhds hm),
    continuousAt_snd (ho.mem_nhds hm)] with u h h' he
  exact hi h h' ((deck_act γ _).trans he)

/-- Match two lifts locally given matching transitions. -/
lemma deck_match (hr : Reg r) {l m : ℂ → T} {e : OpenPartialHomeomorph ℂ ℂ} {z}
    (hz : z ∈ e.source) (hl : ContinuousAt l z) (hm : ContinuousAt m (e z))
    (h : r ∘ l =ᶠ[𝓝 z] r ∘ m ∘ e) :
    ∃ γ : deck r, γ.val ∘ l =ᶠ[𝓝 z] m ∘ e := by
  obtain ⟨γ, hγ⟩ := deck_germ hr (x := l z) (y := m (e z)) h.eq_of_nhds
  refine ⟨γ, ?_⟩
  filter_upwards [(hl.tendsto.prodMk_nhds (hm.comp (e.continuousAt hz)).tendsto).eventually hγ,
    h] using fun _ hg he => hg he

lemma deck_match_patch (hr : Reg r) {l m : ℂ → T} {e : OpenPartialHomeomorph ℂ ℂ} {z}
    (hz : z ∈ e.source) (hl : ContinuousOn l patch) (hm : ContinuousOn m patch)
    (hs : e.source ⊆ patch) (ht : e.target ⊆ patch)
    (hel : EqOn (r ∘ l) p patch) (hem : EqOn (r ∘ m) q patch)
    (h : EqOn p (q ∘ e) e.source) :
    ∃ γ : deck r, γ.val ∘ l =ᶠ[𝓝 z] m ∘ e := by
  refine deck_match hr hz ((hl.mono hs).continuousAt (e.open_source.mem_nhds hz))
    ((hm.mono ht).continuousAt (e.open_target.mem_nhds (e.map_source hz))) ?_
  filter_upwards [e.open_source.mem_nhds hz] with w hw
  exact (hel (hs hw)).trans ((h hw).trans (hem (ht (e.map_source hw))).symm)

lemma Diff.Matches.lifts {D : Diff ι κ} (h : D.Matches P Q) (hr : Reg r)
    {l m} (hl : Lifts P r l) (hm : Lifts Q r m)
    {i j z} (hz : z ∈ (D.e i j).source) :
    ∃ γ : deck r, γ.val ∘ l i =ᶠ[𝓝 z] m j ∘ D.e i j :=
  deck_match_patch hr hz (hl.continuous i) (hm.continuous j)
    (D.source_sub i j) (D.target_sub i j) (hl.eq i) (hm.eq j) (h i j)

/-! ## Lipschitz -/

open scoped NNReal

/-- The graph correspondence between the probes. -/
def locus (K : Set ℂ) (q p : ℂ → S) : Set (ℂ × ℂ) :=
  {u | u ∈ K ×ˢ patch ∧ q u.1 = p u.2}

section
variable [T2Space S]

lemma Plot.compact_locus (hp : Plot g a p) (hq : Probe g K s q) (hc : IsCompact K) :
    IsCompact (locus K q p) :=
  (hc.prod isCompact_patch).of_isClosed_subset
    ((hc.prod isCompact_patch).isClosed.isClosed_eq
      (hq.continuous.comp continuous_fst.continuousOn (fun _ h => h.1))
      (hp.continuous.comp continuous_snd.continuousOn (fun _ h => h.2)))
    inter_subset_left

/-- Uniform local Lipschitz bound for transition germs. -/
lemma Plot.uniform (hp : Plot g a p) (hq : Probe g K s q) (hc : IsCompact K) :
    ∀ᶠ C : ℝ≥0 in atTop, ∀ u ∈ locus K q p, ∀ᶠ v in 𝓝 u,
      v ∈ locus K q p → dist u.2 v.2 ≤ C * dist u.1 v.1 := by
  have h : ∀ᶠ z : ℝ≥0 × (ℂ × ℂ) in atTop ×ˢ 𝓝ˢ (locus K q p),
      z.2 ∈ locus K q p → ∀ᶠ v in 𝓝 z.2,
        v ∈ locus K q p → dist z.2.2 v.2 ≤ z.1 * dist z.2.1 v.1 := by
    refine (hp.compact_locus hq hc).mem_prod_nhdsSet_of_forall ?_
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, he⟩
    obtain ⟨f, hf, hf'⟩ := hq.bridge hp.probe hx hy he
    obtain ⟨C, U, hU, lip⟩ := (hf.smooth.of_le (by simp)).exists_lipschitzOnWith
    have e : ∀ᶠ u : ℂ × ℂ in 𝓝 (x, y), u ∈ locus K q p → u.1 ∈ U ∧ f u.1 = u.2 := by
      filter_upwards [hf', continuousAt_fst hU] with u hu hu' h
      exact ⟨hu', hu h.1.1 h.1.2 h.2⟩
    refine eventually_prod_iff.mpr ⟨_, eventually_ge_atTop C, _, e.eventually_nhds,
      fun {D} hD {u} hu hm => ?_⟩
    filter_upwards [hu] with v hv hv'
    obtain ⟨ux, uy⟩ := hu.self_of_nhds hm
    obtain ⟨vx, vy⟩ := hv hv'
    simpa only [uy, vy] using (lip.weaken hD).dist_le_mul u.1 ux v.1 vx
  filter_upwards [h.curry] with C hC u hu
  exact hC.self_of_nhdsSet u hu hu

variable [Finite ι] {X : Type*} [PseudoMetricSpace X]

/-- If distances agree in germs at every contact (`locus`), Lipschitz estimates from a
dissection pass to the probe, with constant loss independent of the functions. -/
lemma Dissection.transfer (hp : Dissection g n P) (hq : Probe g K s q)
    (hc : IsCompact K) (hv : Convex ℝ K) :
    ∀ᶠ C : ℝ≥0 in atTop, ∀ {F : ι → ℂ → X} {L}, FaceLip L F → ∀ (G : ℂ → X),
      (∀ i, ∀ u ∈ locus K q (P i), ∀ᶠ v in 𝓝 u, v ∈ locus K q (P i) →
        dist (G u.1) (G v.1) = dist (F i u.2) (F i v.2)) →
      LipschitzOnWith (L * C) G K := by
  filter_upwards [eventually_all.mpr (fun i => (hp.plot i).uniform hq hc)]
    with C hC F L hf G he
  refine lipschitzOnWith_of_pointwise hv (fun z _ => ?_)
  rw [eventually_nhdsWithin_iff]
  suffices h : ∀ᶠ z' in 𝓝 z, ∀ i, ∀ w ∈ patch, (z', w) ∈ locus K q (P i) →
      dist (G z) (G z') ≤ ↑(L * C) * dist z z' by
    filter_upwards [h] with z' hh hz'
    obtain ⟨i, w, hw, hwe⟩ := hp.cover (q z')
    exact hh i w hw ⟨⟨hz', hw⟩, hwe.symm⟩
  refine eventually_all.mpr fun i => isCompact_patch.eventually_forall_of_forall_eventually
    (fun w _ => ?_)
  by_cases hw : (z, w) ∈ locus K q (P i)
  · filter_upwards [he i _ hw, hC i _ hw] with v he' hb hv
    rw [he' hv, NNReal.coe_mul, mul_assoc]
    exact ((hf i).dist_le_mul w hw.1.2 v.2 hv.1.2).trans
      (mul_le_mul_of_nonneg_left (hb hv) L.coe_nonneg)
  · filter_upwards [((hp.plot i).compact_locus hq hc).isClosed.isOpen_compl.mem_nhds hw]
      using fun _ h h' => (h h').elim

lemma Dissection.probe_lip (hp : Dissection g n P) (hq : Probe g K s q)
    (hc : IsCompact K) (hv : Convex ℝ K) :
    ∀ᶠ C : ℝ≥0 in atTop, ∀ {F : S → X} {L}, FaceLip L (fun i => F ∘ P i) →
      LipschitzOnWith (L * C) (F ∘ q) K := by
  filter_upwards [hp.transfer (X := X) hq hc hv] with C hC F L hf
  refine hC hf _ fun i u hu => .of_forall fun v hv => ?_
  simp only [Function.comp_apply, hu.2, hv.2]

lemma Dissection.probe_lip_lift (hp : Dissection g n P) (hq : Probe g K s q)
    (hc : IsCompact K) (hv : Convex ℝ K) (hr : Reg r) {l m}
    (hl : Lifts P r l) (hm : ContinuousOn m K) (hem : EqOn (r ∘ m) q K) :
    ∀ᶠ C : ℝ≥0 in atTop, ∀ {F : T → X} {L}, FaceLip L (fun i => F ∘ l i) →
      (∀ γ : deck r, ∀ x y,
        dist (F (γ.val x)) (F (γ.val y)) = dist (F x) (F y)) →
      LipschitzOnWith (L * C) (F ∘ m) K := by
  filter_upwards [hp.transfer (X := X) hq hc hv] with C hC F L hf hdeck
  refine hC hf _ fun i u hu => ?_
  have he (v) (h : v ∈ locus K q (P i)) : r (m v.1) = r (l i v.2) :=
    (hem h.1.1).trans (h.2.trans (hl.eq i h.1.2).symm)
  obtain ⟨γ, hγ⟩ := deck_germ hr (he u hu)
  rw [← eventually_nhdsWithin_iff]
  have h : ContinuousOn (fun v => (m v.1, l i v.2)) (locus K q (P i)) :=
    (hm.comp continuous_fst.continuousOn (fun _ h => h.1.1)).prodMk
      ((hl.continuous i).comp continuous_snd.continuousOn (fun _ h => h.1.2))
  filter_upwards [(h u hu).tendsto.eventually hγ, self_mem_nhdsWithin] with v h' hv
  simpa only [Function.comp_apply, hγ.self_of_nhds (he u hu), h' (he v hv)]
    using (hdeck γ (m u.1) (m v.1)).symm

variable [Finite κ]

lemma Dissection.lip (hp : Dissection g n P) (hq : Dissection g m Q) :
    ∃ C : ℝ≥0, ∀ {F : S → X} {L}, FaceLip L (fun i => F ∘ P i) →
      FaceLip (L * C) (fun i => F ∘ Q i) := by
  obtain ⟨C, hC⟩ := (eventually_all.mpr (fun i =>
    hp.probe_lip (X := X) (hq.plot i).probe isCompact_patch convex_patch)).exists
  exact ⟨C, fun hf i => hC i hf⟩

lemma Dissection.lip_lift (hp : Dissection g n P) (hq : Dissection g m Q) (hr : Reg r)
    {l l'} (hl : Lifts P r l) (hl' : Lifts Q r l') :
    ∃ C : ℝ≥0, ∀ {F : T → X} {L}, FaceLip L (fun i => F ∘ l i) →
      (∀ γ : deck r, ∀ x y,
        dist (F (γ.val x)) (F (γ.val y)) = dist (F x) (F y)) →
      FaceLip (L * C) (fun i => F ∘ l' i) := by
  obtain ⟨C, hC⟩ := (eventually_all.mpr (fun i =>
    hp.probe_lip_lift (X := X) (hq.plot i).probe isCompact_patch convex_patch hr hl
      (hl'.continuous i) (hl'.eq i))).exists
  exact ⟨C, fun hf h i => hC i hf h⟩

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
