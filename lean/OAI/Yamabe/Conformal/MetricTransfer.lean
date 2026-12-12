module

public import OAI.Yamabe.Conformal.MetricAgreement
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.BundleTangentRegularity

/-!
# Transfer of smooth metrics

Identify the two models of a tangent space by the differential of the
preferred chart. This identification intertwines inverse chart derivatives
and preserves the coefficients of a metric. Since smoothness can be tested
on these coefficients, metrics transfer in both directions.
-/

namespace OAI

noncomputable section

open Set Filter Topology
open scoped Yamabe.NormedInstances Manifold ContDiff

namespace Yamabe.Conformal

open Manifolds Yamabe

section General

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "chart" => chartAt E
local notation "Tx" => TangentSpace 𝓘(ℝ, E)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X]

/-! ## Mathlib metric coefficients as trivialization coordinates -/

-- Fiber of the bundle of bilinear forms
private abbrev TangentBilinear (x : X) :=
    Tx x →L[ℝ] Tx x →L[ℝ] Bundle.Trivial X ℝ x

private abbrev tangentBilinearTrivialization (x : X) :=
    trivializationAt (Gram E) (TangentBilinear E) x

variable {E}

private def chartBilinear (q : ∀ x : X, TangentBilinear E x) (x z : X) : Gram E :=
  (tangentBilinearTrivialization E x ⟨z, q z⟩).2

private def SmoothBilinearSection (q : ∀ x : X, TangentBilinear E x) :=
  ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, Gram E)) ∞
    (fun z ↦ (⟨z, q z⟩ : Bundle.TotalSpace (Gram E) (TangentBilinear E)))

variable {x z : X} {y : E}

private theorem mem_bilinearTrivialization (hz : z ∈ (chart x).source) :
    z ∈ (tangentBilinearTrivialization E x).baseSet :=
  ⟨hz, hz, Set.mem_univ _⟩

private theorem symm_trivialization_eq_mfderiv (hy : y ∈ (chart x).target) (u : E) :
    (trivializationAt E Tx x).symm ((chart x).symm y) u =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart x).symm y u := by
  rw [← (trivializationAt E Tx x).symmL_apply (R := ℝ) ((chart x).map_target hy)]
  rw [TangentBundle.symmL_trivializationAt ((chart x).map_target hy)]
  simp
  congr 2
  exact (chart x).right_inv hy

private theorem chartBilinear_apply (q : ∀ x : X, TangentBilinear E x) (hy : y ∈ (chart x).target)
    (u v : E) :
    chartBilinear q x ((chart x).symm y) u v =
      q _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart x).symm y u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart x).symm y v) := by
  have ht : _ ∈ (trivializationAt E Tx x).baseSet := (chart x).map_target hy
  have hr : (chart x).symm y ∈ (trivializationAt ℝ (Bundle.Trivial X ℝ) x).baseSet := mem_univ _
  refine (inCoordinates_apply_eq₂ (ϕ := q _) (v := u) (w := v) ht ht hr).trans ?_
  rw [symm_trivialization_eq_mfderiv hy, symm_trivialization_eq_mfderiv hy]
  simp

variable [Space X] [CompatibleCharts 𝓘(ℝ, E) X]

-- Smoothness of the section can be tested in each local trivialization.
private theorem smoothSection_iff (q : ∀ x : X, TangentBilinear E x) :
    SmoothBilinearSection q ↔ ∀ (x z : X),
      z ∈ (chart x).source → SmoothAt ⊤ (chartBilinear q x) z := by
  constructor
  · intro h x z hz
    apply SmoothAt.of_eventually_contMDiffAt (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, Gram E))
    filter_upwards [(chart x).open_source.mem_nhds hz] with z hz
    exact ((tangentBilinearTrivialization E x).contMDiffAt_section_iff
      (mem_bilinearTrivialization hz)).mp (h z)
  · intro h x
    have hx := mem_chart_source E x
    exact ((tangentBilinearTrivialization E x).contMDiffAt_section_iff
      (mem_bilinearTrivialization hx)).mpr
      ((h x x hx).contMDiffAt _ _)

/-! ## Transport via tangent equivalence -/

variable {F : Type*} [Model X F] [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel X ⊤]

-- Identify the tangent models using the preferred chart at the base point.
variable (E) in
private def tangentEquiv (z : X) : F ≃L[ℝ] E :=
  ((localInverse_chart (mem_chart_source E z)).of_le le_top).diffEquiv

private theorem mfderiv_symm_chart (hy : y ∈ (chart x).target) (u : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart x).symm y u =
      tangentEquiv E ((chart x).symm y) (diff (chart x).symm y u) := by
  -- Both compute the derivative of a chart transition.
  let z := (chart x).symm y
  have h := (localInverse_chart_symm hy).smoothAt
  have md := (h.contMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E)).mdifferentiableAt (by simp)
  change _ = (diff (chart z) z ∘L diff (chart x).symm y) u
  rw [← diff_comp (f := (chart x).symm)
      ((localInverse_chart (mem_chart_source E z)).smoothAt.of_le le_top) (h.of_le le_top),
    diff_selfModel, md.mfderiv]
  simp [writtenInExtChartAt, z]
  rfl

private def TangentAgreement (q : ∀ x : X, TangentBilinear E x) (G : Riemannian X) :=
  ∀ (z : X) (u v : F), q z (tangentEquiv E z u) (tangentEquiv E z v) = G z u v

variable {q : ∀ x : X, TangentBilinear E x} {G : Riemannian X}

private theorem TangentAgreement.pull (h : TangentAgreement q G) (hy : y ∈ (chart x).target)
    (u v : E) :
    q _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart x).symm y u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart x).symm y v) =
      G.pull (chart x).symm y u v := by
  rw [mfderiv_symm_chart hy, mfderiv_symm_chart hy]
  exact h _ _ _

private def chartDifferentialEquiv (hz : z ∈ (chart x).source) : F ≃L[ℝ] E :=
  ((localInverse_chart hz).of_le le_top).diffEquiv

private theorem TangentAgreement.coeff (h : TangentAgreement q G)
    (hz : z ∈ (chart x).source) (u v : E) :
    chartBilinear q x z u v = G z ((chartDifferentialEquiv hz).symm u)
      ((chartDifferentialEquiv hz).symm v) := by
  have hy := (chart x).map_source hz
  have he : chartBilinear q x ((chart x).symm (chart x z)) u v =
      G ((chart x).symm (chart x z)) ((chartDifferentialEquiv hz).symm u)
      ((chartDifferentialEquiv hz).symm v) :=
      (chartBilinear_apply q hy u v).trans (h.pull hy u v)
  rwa [(chart x).left_inv hz] at he

variable [CompleteSpace F]

private theorem TangentAgreement.local_iff (h : TangentAgreement q G)
    (hz : z ∈ (chart x).source) :
    SmoothAt ⊤ (chartBilinear q x) z ↔ (tangentBundle X).gram.SmoothSectionAt ⊤ G z := by
  -- Both pullbacks are along bundle maps that are smooth here.
  have hd : ((tangentBundle X).hom 1).SmoothSectionAt ⊤ (diff (chart x)) z := by
    simpa only [tangentBundle_self, Bundle.pull_one] using
      (localInverse_chart hz).smoothAt.smoothSectionAt_diff (m := ⊤) le_top
  have h1 : (1 : VectorBundle X E).gram = 1 := by
    rw [Bundle.gram, Bundle.hom_one_one, Bundle.hom_one_one]
  rw [← Bundle.smoothSectionAt_one, ← h1]
  constructor
  · intro hq
    apply Bundle.SmoothSectionAt.congr_of_eventuallyEq (Bundle.SmoothSectionWithin.gram_pull hq hd)
    filter_upwards [(chart x).open_source.mem_nhds hz] with z hz
    ext u v
    change G z u v = chartBilinear q x z (chartDifferentialEquiv hz u) (chartDifferentialEquiv hz v)
    rw [h.coeff hz, (chartDifferentialEquiv hz).symm_apply_apply,
      (chartDifferentialEquiv hz).symm_apply_apply]
  · intro hG
    apply Bundle.SmoothSectionAt.congr_of_eventuallyEq
      (Bundle.SmoothSectionWithin.gram_pull hG (hd.clm_inverse ⟨chartDifferentialEquiv hz, rfl⟩))
    filter_upwards [(chart x).open_source.mem_nhds hz] with z hz
    change _ = (G z).pull ((chartDifferentialEquiv hz).toContinuousLinearMap.inverse)
    rw [ContinuousLinearMap.inverse_equiv]
    ext
    exact h.coeff hz _ _

/-! ## Transfer -/

variable (E X) in
/-- Mathlib smooth metrics (also for other dimensions). -/
public abbrev ManifoldMetric :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) (M := X))

/-- Equality of chart metric tensors. -/
@[expose] public def ChartAgreement (g : ManifoldMetric E X) (G : Riemannian X) :=
  ∀ {x : X} {y : E}, y ∈ (chart x).target → ∀ u v : E,
    g.inner _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart x).symm y u)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart x).symm y v) = G.pull (chart x).symm y u v

public theorem exists_riemannian (g : ManifoldMetric E X) :
    ∃ G : Riemannian X, G.SmoothMetric ⊤ ∧ ChartAgreement g G := by
  let b : X → Gram E := g.inner
  let H : Riemannian X := fun x ↦ (b x).pull (tangentEquiv E x)
  have h : TangentAgreement g.inner H := fun _ _ _ ↦ rfl
  refine ⟨H, fun x ↦ ?_, fun hy u v ↦ h.pull hy u v⟩
  have hx := mem_chart_source E x
  refine ⟨(h.local_iff hx).mp ((smoothSection_iff _).mp g.contMDiff _ _ hx), .of_forall fun z ↦ ?_⟩
  exact IsGram.pull (g := b z) ⟨g.symm _, fun {_} ↦ g.pos _ _⟩ (tangentEquiv E z).injective

-- Bounded-ball condition needed on Mathlib side, automatic by
-- finite dimensionality.
private theorem gram_unitBall_bounded [FiniteDimensional ℝ E] {b : Gram E} (hb : IsGram b) :
    Bornology.IsVonNBounded ℝ {u | b u u < 1} := by
  rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le]
  exact ⟨√‖b.inverse‖, fun u hu ↦
    Real.le_sqrt_of_sq_le ((hb.norm_sq_le u).trans (mul_le_of_le_one_right
      (norm_nonneg b.inverse) (le_of_lt hu)))⟩

variable (E) in
public theorem exists_manifoldMetric [FiniteDimensional ℝ E] (hG : G.SmoothMetric ⊤) :
    ∃ g : ManifoldMetric E X, ChartAgreement g G := by
  let b : X → Gram E := fun x ↦ (G x).pull (tangentEquiv E x).symm
  have hb (x : X) : IsGram (b x) :=
    (hG x).isGram.pull (tangentEquiv E x).symm.injective
  let q : ∀ x : X, TangentBilinear E x := b
  have h : TangentAgreement q G := by
    intro x u v
    change G x ((tangentEquiv E x).symm (tangentEquiv E x u))
      ((tangentEquiv E x).symm (tangentEquiv E x v)) = _
    rw [(tangentEquiv E x).symm_apply_apply, (tangentEquiv E x).symm_apply_apply]
  have hs : SmoothBilinearSection q :=
    (smoothSection_iff _).mpr fun _ z hz ↦ (h.local_iff hz).mpr (hG z).1
  let g : ManifoldMetric E X :=
    { inner := q
      symm x := (hb x).symm
      pos x _ := (hb x).pos
      isVonNBounded x := gram_unitBall_bounded (E := E) (hb x)
      contMDiff := hs }
  exact ⟨g, fun hy u v ↦ h.pull hy u v⟩

end General

/-! ## Four-dimensional specialization -/

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4]
  [ChartedSpace Coord4 X] [IsManifold (𝓡 4) ∞ X]

private theorem metricAgreement_of_chartAgreement {g : SmoothMetric X} {G : Riemannian X}
    (hG : G.SmoothMetric ⊤)
    (h : ChartAgreement g G) : MetricAgreement g G := by
  refine ⟨hG, fun hy ↦ ?_⟩
  ext
  exact h hy _ _

variable [RegularModel X ⊤] [CompatibleCharts (𝓡 4) X]

public theorem exists_matching_riemannian (g : SmoothMetric X) : ∃ G :
    Riemannian X, MetricAgreement g G := by
  obtain ⟨G, hG, h⟩ := exists_riemannian g
  exact ⟨G, metricAgreement_of_chartAgreement hG h⟩

public theorem exists_matching_smoothMetric {G : Riemannian X} (hG : G.SmoothMetric ⊤) :
    ∃ g : SmoothMetric X, MetricAgreement g G := by
  obtain ⟨g, h⟩ := exists_manifoldMetric Coord4 hG
  exact ⟨g, metricAgreement_of_chartAgreement hG h⟩

end Yamabe.Conformal

end

end OAI
