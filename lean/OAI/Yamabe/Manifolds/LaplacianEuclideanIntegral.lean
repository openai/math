module

public import OAI.Yamabe.NormedInstances.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace OAI

/-!
# A divergence theorem and a divergence formula on measurable sets

If a locally Lipschitz vector field has compact support on a measurable
set with uniqueness of derivatives and vanishes at boundary
points, its integral of divergence vanishes.
Instead of arguing that the boundary has measure zero (which may fail),
we prove the zero extension Lipschitz and apply Rademacher.

We also relate ordinary divergence and covariant divergence in coordinates,
using only metric compatibility, zero torsion and the density scaling law.
-/

namespace Yamabe.Manifolds.DivergenceIntegral

open Filter Set Function MeasureTheory Measure Module
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {C : ℝ≥0}

/-- Propagating a Lipschitz bound off support. -/
lemma lipschitzWith_of_support {k : Set E} (hk : IsClosed k) {f : E → E}
    (hf : LipschitzOnWith C f k) (h : support f ⊆ interior k) :
    LipschitzWith C f := by
  have hzero : ∀ x ∉ k, f x = 0 :=
    fun _ hx => not_ne_iff.mp fun hx' => hx (interior_subset (h hx'))
  have cross : ∀ x ∈ k, ∀ y ∉ k, dist (f x) (f y) ≤ C * dist x y := by
    intro x hx y hy
    have cov : Metric.closedBall x (dist x y) ⊆ k ∪ (interior k)ᶜ :=
      fun _ _ => or_iff_not_imp_left.mpr fun h₁ h₂ => h₁ (interior_subset h₂)
    obtain ⟨z, hz, hzk, hzi⟩ := isPreconnected_closed_iff.mp
      (convex_closedBall _ _).isPreconnected _ _ hk isOpen_interior.isClosed_compl cov
      ⟨x, Metric.mem_closedBall_self dist_nonneg, hx⟩
      ⟨y, Metric.mem_closedBall'.mpr le_rfl, mt (@interior_subset _ _ _ y) hy⟩
    have hz0 : f z = 0 := not_ne_iff.mp fun hz' => hzi (h hz')
    rw [hzero y hy, ← hz0]
    exact (hf.dist_le_mul x hx z hzk).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall'.mp hz) C.2)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hx : x ∈ k <;> by_cases hy : y ∈ k
  · exact hf.dist_le_mul x hx y hy
  · exact cross x hx y hy
  · rw [dist_comm, dist_comm x]; exact cross y hy x hx
  · rw [hzero x hx, hzero y hy, dist_self]
    exact mul_nonneg C.2 dist_nonneg

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

lemma int_lineDeriv {f : E → ℝ} (hf : LipschitzWith C f) (hc : HasCompactSupport f)
    (v : E) :
    Integrable (fun x => lineDeriv ℝ f x v) μ ∧ ∫ x, lineDeriv ℝ f x v ∂μ = 0 := by
  constructor
  · refine ((hf.locallyIntegrable_lineDeriv v).integrableOn_isCompact hc)
      |>.integrable_of_forall_notMem_eq_zero ?_
    intro x hx
    rw [(notMem_tsupport_iff_eventuallyEq.mp hx).lineDeriv_eq]
    simp [lineDeriv]
  · have h := (LipschitzWith.const (1 : ℝ)).integral_lineDeriv_mul_eq
      (μ := μ) hf hc (-v)
    have h0 (x : E) : lineDeriv ℝ (fun _ => (1 : ℝ)) x (-v) = 0 := by simp [lineDeriv]
    simpa [h0] using h.symm

lemma integral_trace_eq_zero {f : E → E} (hf : LipschitzWith C f) (hc : HasCompactSupport f) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ f x) ∂μ = 0 := by
  let b := Module.finBasis ℝ E
  let c i := (b.coord i).toContinuousLinearMap
  have he (i) := int_lineDeriv μ ((c i).lipschitzWith.comp hf)
    (hc.comp_left (map_zero _)) (b i)
  calc
    _ = ∫ x, ∑ i, lineDeriv ℝ (c i ∘ f) x (b i) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.ae_differentiableAt] with x hx
      rw [LinearMap.trace_eq_matrix_trace _ b, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
      exact (((c i).hasFDerivAt.comp x hx.hasFDerivAt).hasLineDerivAt (b i)).lineDeriv.symm
    _ = 0 := by
      rw [integral_finsetSum _ fun i _ => (he i).1]
      exact Finset.sum_eq_zero fun i _ => (he i).2

/-- Divergence integrates to zero for a compactly supported vector field on `s`
that vanishes outside the interior. The boundary need not be smooth. -/
public theorem setIntegral_trace_eq_zero {s : Set E} (hs : MeasurableSet s)
    (hs' : UniqueDiffOn ℝ s) {f : E → E} (hf : LocallyLipschitzOn s f)
    (hb : s ∩ support f ⊆ interior s) {k : Set E} (hk : IsCompact k) (hks : k ⊆ s)
    (hkf : s ∩ support f ⊆ k) :
    ∫ x in s, LinearMap.trace ℝ E (fderivWithin ℝ f s x) ∂μ = 0 := by
  let g := s.indicator f
  have e : EqOn f g s := fun _ hx => (indicator_of_mem hx f).symm
  have sup : support g ⊆ k := (support_indicator.trans_subset hkf)
  have gc : HasCompactSupport g := .of_support_subset_isCompact hk sup
  obtain ⟨L, hL⟩ := (hf.mono hks).exists_lipschitzOnWith_of_compact hk
  have hg : LipschitzWith L g := by
    refine lipschitzWith_of_support hk.isClosed ?_ ?_
    · intro x hx y hy
      rw [← e (hks hx), ← e (hks hy)]
      exact hL hx hy
    · intro x hx
      have hx' : x ∈ s ∩ support f := support_indicator.subset hx
      have hsx := mem_interior_iff_mem_nhds.mp (hb hx')
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hsx, (hf.continuousOn.continuousAt hsx).eventually_ne hx'.2]
        with y hy hy'
      exact hkf ⟨hy, hy'⟩
  rw [← integral_trace_eq_zero μ hg gc, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [hg.ae_differentiableAt] with x hx
  by_cases h : x ∈ s
  · rw [indicator_of_mem h, fderivWithin_congr e (e h), hx.fderivWithin (hs' x h)]
  · have ht : x ∉ tsupport g := fun hx => h (hks (closure_minimal sup hk.isClosed hx))
    rw [indicator_of_notMem h, (notMem_tsupport_iff_eventuallyEq.mp ht).fderiv_eq]
    simp

end

/-! ## Algebra of density-weighted divergence -/

open Polynomial in
lemma hasDerivAt_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  rw [← Matrix.derivative_det_one_add_X_smul]
  refine (Polynomial.hasDerivAt _ _).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [eval_det, ← Matrix.smul_eq_mul_diagonal]

variable [FiniteDimensional ℝ E]

lemma hasDerivAt_abs_det (A : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ => |LinearMap.det (1 + t • A).toLinearMap|)
      (LinearMap.trace ℝ E A) 0 := by
  have hd : HasDerivAt (fun t : ℝ => LinearMap.det (1 + t • A).toLinearMap)
      (LinearMap.trace ℝ E A) 0 := by
    rw [LinearMap.trace_eq_matrix_trace _ (Module.finBasis ℝ E)]
    refine (hasDerivAt_det _).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← LinearMap.det_toMatrix (Module.finBasis ℝ E)]
    simp
  exact hd.congr_of_eventuallyEq
    ((hd.continuousAt.eventually (lt_mem_nhds (by simp))).mono fun _ ht => abs_of_pos ht)

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

local notation "G" => E →L[ℝ] E →L[ℝ] ℝ

lemma fderiv_density {den : (G) → ℝ} {h : G} (hd : DifferentiableAt ℝ den h)
    (hp : ∀ (A : E →L[ℝ] E) (h' : G), (∀ v w, h' v w = h (A v) (A w)) →
      den h' = |LinearMap.det A.toLinearMap| * den h)
    (A : E →L[ℝ] E) (b : G) (hb : ∀ v w, b v w = h (A v) w + h v (A w)) :
    fderiv ℝ den h b = LinearMap.trace ℝ E A * den h := by
  -- Test on the curve t ↦ (1+tA)⁎ h.
  let c : G := h.bilinearComp A A
  let F (t : ℝ) := h + t • b + t^2 • c
  have hF : HasDerivAt F b 0 := by
    have H := hasDerivAt_id' (0 : ℝ)
    simpa using! (((H.smul_const b).const_add h).add ((H.pow 2).smul_const c))
  refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hF (by simp [F])).unique ?_
  refine ((hasDerivAt_abs_det A).mul_const (den h)).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun t => hp (1 + t • A) (F t) fun v w => ?_
  simp [F, c, ContinuousLinearMap.bilinearComp_apply, hb]
  ring

/-- In a chart, the density times the covariant divergence of a vector field
is the ordinary divergence of the density times the vector field.

Here `A` is the Christoffel symbol applied to `Y x`; `hb` uses metric
compatibility, and `hN` uses zero torsion. -/
public theorem divergence_density {s : Set E} {x : E}
    {den : (G) → ℝ} {g : E → G} {Y : E → E}
    (hs : UniqueDiffWithinAt ℝ s x) (hg : DifferentiableWithinAt ℝ g s x)
    (hY : DifferentiableWithinAt ℝ Y s x) (hd : DifferentiableAt ℝ den (g x))
    (hp : ∀ (A : E →L[ℝ] E) (h : G), (∀ v w, h v w = g x (A v) (A w)) →
      den h = |LinearMap.det A.toLinearMap| * den (g x))
    (A N : E →L[ℝ] E)
    (hb : ∀ v w, fderivWithin ℝ g s x (Y x) v w = g x (A v) w + g x v (A w))
    (hN : ∀ v, N v = fderivWithin ℝ Y s x v + A v) :
    den (g x) * LinearMap.trace ℝ E N =
      LinearMap.trace ℝ E (fderivWithin ℝ ((den ∘ g) • Y) s x) := by
  have hρ := hd.hasFDerivAt.comp_hasFDerivWithinAt x hg.hasFDerivWithinAt
  have htrace (ℓ : E →L[ℝ] ℝ) :
      LinearMap.trace ℝ E (ℓ.smulRight (Y x)) = ℓ (Y x) :=
    LinearMap.trace_smulRight ℓ.toLinearMap (Y x)
  have hNeq : N = fderivWithin ℝ Y s x + A := by ext v; exact hN v
  rw [hNeq, fderivWithin_smul hs hρ.differentiableWithinAt hY, hρ.fderivWithin hs]
  simp only [ContinuousLinearMap.toLinearMap_add, map_add, htrace,
    ContinuousLinearMap.comp_apply, fderiv_density hd hp A _ hb,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, comp_apply]
  ring

end Yamabe.Manifolds.DivergenceIntegral

end OAI
