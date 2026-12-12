module

public import OAI.NumberTheory.Transcendence.TensorRate.Width
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import OAI.NumberTheory.Transcendence.Shared.GaussianAbsolute

/-
Modified port from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
OAI/LinearAlgebra/SpectralBooks/{Width,TriangleWidth,MinkowskiSupport}.lean
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.TensorRate

/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace DiagonalPrice

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function of a finite nonempty set of sites. -/
def support (S : Finset E) (hS : S.Nonempty) (u : E) : ℝ :=
  S.sup' hS (fun x ↦ ⟪u, x⟫)

theorem support_insert (S : Finset E) (hS : S.Nonempty) (v u : E) :
    support (insert v S) (Finset.insert_nonempty v S) u =
      max ⟪u, v⟫ (support S hS u) :=
  Finset.sup'_insert hS _

theorem support_smul (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support (S.image (a • ·)) (hS.image _) u = a * support S hS u := by
  unfold support
  rw [Finset.sup'_image]
  simpa only [Function.comp_apply, real_inner_smul_right] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

theorem support_nonneg_of_zero_mem {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    0 ≤ support S ⟨0, h0⟩ u := by
  simpa only [support, inner_zero_right] using S.le_sup' (fun x ↦ ⟪u, x⟫) h0

/-- Directions at which the origin supports the given configuration. -/
def normalConeAtZero (S : Finset E) : Set E :=
  {u | ∀ x ∈ S, ⟪u, x⟫ ≤ 0}

theorem mem_normalConeAtZero_iff {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    u ∈ normalConeAtZero S ↔ support S ⟨0, h0⟩ u = 0 := by
  change (∀ x ∈ S, ⟪u, x⟫ ≤ 0) ↔ _
  rw [← Finset.sup'_le_iff ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)]
  exact ⟨(le_antisymm · (support_nonneg_of_zero_mem h0 u)), Eq.le⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_normalConeAtZero (S : Finset E) : MeasurableSet (normalConeAtZero S) := by
  have heq : normalConeAtZero S = ⋂ x ∈ (S : Set E), {u : E | ⟪u, x⟫ ≤ 0} := by
    ext
    simp [normalConeAtZero]
  rw [heq]
  exact .biInter S.countable_toSet fun x _ ↦
    measurableSet_le (f := fun u : E ↦ ⟪u, x⟫) (by fun_prop) measurable_const

/-- Gaussian mean width, normalized to give a segment its Euclidean length. -/
def meanWidth (S : Finset E) (hS : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u, support S hS u ∂stdGaussian E

theorem integrable_support (S : Finset E) (hS : S.Nonempty) :
    Integrable (support S hS) (stdGaussian E) := by
  have heq : support S hS = S.sup' hS (fun x u ↦ ⟪u, x⟫) := by
    funext u
    exact (Finset.sup'_apply hS (fun (x u : E) ↦ ⟪u, x⟫) u).symm
  rw [heq]
  refine Finset.sup'_induction hS _ (p := fun f : E → ℝ ↦ Integrable f (stdGaussian E))
    (fun _ hf _ hg ↦ hf.sup hg) (fun x _ ↦ ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const x

omit [BorelSpace E] in
theorem meanWidth_smul (S : Finset E) (hS : S.Nonempty) {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (S.image (a • ·)) (hS.image _) = a * meanWidth S hS := by
  simp only [meanWidth, support_smul S hS _ ha, integral_const_mul, ← mul_assoc]
  rw [mul_comm (Real.sqrt _)]

/-- The exact width increment upon adjoining a site to a dilation. -/
theorem meanWidth_insert_smul_sub (S : Finset E) (hS : S.Nonempty) (v : E)
    {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
      meanWidth (S.image (a • ·)) (hS.image _) =
    Real.sqrt (2 * Real.pi) *
      ∫ u, max (⟪u, v⟫ - a * support S hS u) 0 ∂stdGaussian E := by
  unfold meanWidth
  rw [← mul_sub, ← integral_sub (integrable_support _ _) (integrable_support _ _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [support_insert _ (hS.image _), support_smul S hS u ha]
  rcases le_total ⟪u, v⟫ (a * support S hS u) with h | h
  · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  · simp [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]

private theorem tendsto_max_sub_mul (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun a : ℝ ↦ max (b - a * s) 0) atTop
      (𝓝 (if s = 0 then max b 0 else 0)) := by
  by_cases h : s = 0
  · simp [h]
  · simp only [h, ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (b / s)] with a ha
    exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h))).mp ha))).symm

/-- The large-dilation limit in the width-marginal formula, using the equivalent
Gaussian integral of the support function. -/
theorem tendsto_meanWidth_insert_smul_sub {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    Tendsto (fun a : ℝ ↦
      meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
        meanWidth (S.image (a • ·)) (Finset.Nonempty.image ⟨0, h0⟩ _)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E)) := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have hv : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  rw [← integral_indicator (measurableSet_normalConeAtZero S)]
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (fun u : E ↦ max ⟪u, v⟫ 0)
      (μ := stdGaussian E) (F := fun (a : ℝ) u ↦ max (⟪u, v⟫ - a * support S hS u) 0)
      ?_ ?_ (hv.sup (integrable_const 0)) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact (meanWidth_insert_smul_sub S hS v ha).symm
  · exact .of_forall fun a ↦
      ((hv.sub ((integrable_support S hS).const_mul a)).sup (integrable_const 0)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (mul_nonneg ha (support_nonneg_of_zero_mem h0 u))) le_rfl
  · refine ae_of_all _ fun u ↦ ?_
    simpa only [Set.indicator_apply, mem_normalConeAtZero_iff h0] using
      tendsto_max_sub_mul ⟪u, v⟫ (support_nonneg_of_zero_mem h0 u)

/-- Right derivative at the instant when the added site separates from the origin. -/
theorem hasDerivWithinAt_meanWidth_insert {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    HasDerivWithinAt
      (fun h : ℝ ↦ meanWidth (insert (h • v) S) (Finset.insert_nonempty _ _))
      (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E) (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  apply ((tendsto_meanWidth_insert_smul_sub h0 v).comp tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : (0 : ℝ) < h := hh
  have hS : S.Nonempty := ⟨0, h0⟩
  have hmove := meanWidth_smul (insert (h • v) S) (Finset.insert_nonempty _ _)
    (inv_nonneg.mpr hp.le)
  simp only [Finset.image_insert, inv_smul_smul₀ hp.ne'] at hmove
  simp only [Function.comp_apply, slope_def_field, zero_smul, Finset.insert_eq_of_mem h0,
    sub_zero, hmove, meanWidth_smul S hS (inv_nonneg.mpr hp.le)]
  ring

end

end

end DiagonalPrice

/-! # Gaussian mean width of segments and triangles -/

namespace DiagonalPrice

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalized_integral_abs_inner (x : E) :
    Real.sqrt (2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian E) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian E)) =
      ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

private theorem twice_range_of_three (a b c : ℝ) :
    2 * (max a (max b c) + max (-a) (max (-b) (-c))) =
      |a - b| + |b - c| + |c - a| := by
  grind [abs_eq_max_neg]

private theorem integral_precomp_neg (f : E → ℝ) (hf : AEStronglyMeasurable f (stdGaussian E)) :
    (∫ u, f (-u) ∂(stdGaussian E)) = ∫ u, f u ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian E).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]

/-- The Gaussian mean width of three vertices equals their half-perimeter, allowing
repeated or collinear vertices. -/
theorem meanWidth_triangle [DecidableEq E] (a b c : E) :
    meanWidth {a, b, c} (Finset.insert_nonempty _ _) =
      (dist a b + dist b c + dist c a) / 2 := by
  let f (u : E) := max ⟪u, a⟫ (max ⟪u, b⟫ ⟪u, c⟫)
  have hproj (v : E) : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  have hf : Integrable f (stdGaussian E) := (hproj a).sup ((hproj b).sup (hproj c))
  have hf' : Integrable (fun u ↦ f (-u)) (stdGaussian E) := by
    simp only [f, inner_neg_left]
    exact (hproj a).neg.sup ((hproj b).neg.sup (hproj c).neg)
  have hwidth (u : E) :
      2 * (f u + f (-u)) = |⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫| := by
    simpa only [f, inner_neg_left, inner_sub_right] using
      twice_range_of_three ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫
  have heq := congrArg (fun g : E → ℝ ↦ ∫ u, g u ∂(stdGaussian E)) (funext hwidth)
  rw [integral_const_mul, integral_add hf hf', integral_precomp_neg f hf.aestronglyMeasurable,
    integral_add ((hproj (a - b)).abs.fun_add (hproj (b - c)).abs) (hproj (c - a)).abs,
    integral_add (hproj (a - b)).abs (hproj (b - c)).abs] at heq
  have hs : support {a, b, c} (Finset.insert_nonempty _ _) = f := by
    funext u
    simp only [support, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, f]
  unfold meanWidth
  rw [hs]
  simp only [dist_eq_norm]
  linarith only [congrArg (Real.sqrt (2 * Real.pi) * ·) heq,
    normalized_integral_abs_inner (a - b), normalized_integral_abs_inner (b - c),
    normalized_integral_abs_inner (c - a)]

/-- A segment has normalized mean width equal to its length. -/
theorem meanWidth_pair [DecidableEq E] (a b : E) :
    meanWidth {a, b} (Finset.insert_nonempty _ _) = dist a b := by
  simpa [dist_comm b a] using meanWidth_triangle a b b

end

end DiagonalPrice

/-! # Support functions of Minkowski sums and continuity of Gaussian mean width -/

namespace DiagonalPrice

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support functions add under Minkowski addition of finite configurations. -/
theorem support_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (fun v ↦ ⟪u, v⟫) hx) (T.le_sup' (fun v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' hS (fun v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' hT (fun v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (fun v ↦ ⟪u, v⟫) (Finset.add_mem_add hx hy)

/-- Support function restricted to the unit sphere, with its uniform topology. -/
def sphereSupport (S : Finset E) (hS : S.Nonempty) : C(sphere (0 : E) 1, ℝ) where
  toFun u := support S hS u
  continuous_toFun := Continuous.finset_sup'_apply hS (fun _ _ ↦
    continuous_subtype_val.inner continuous_const)

/-- The continuous functions generating the triangle approximation space. -/
def triangleSupports (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set C(sphere (0 : E) 1, ℝ) :=
  {f | ∃ a b c : E, f = sphereSupport {a, b, c} (Finset.insert_nonempty _ _)}

theorem sphereSupport_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    sphereSupport (S + T) (hS.add hT) = sphereSupport S hS + sphereSupport T hT := by
  ext u
  exact support_add S T hS hT u

theorem sphereSupport_zero : sphereSupport ({0} : Finset E) (Finset.singleton_nonempty _) = 0 := by
  ext u
  simp [sphereSupport, support]

theorem support_smul_direction (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support S hS (a • u) = a * support S hS u := by
  unfold support
  simpa only [real_inner_smul_left, Function.comp_def] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

/-- Adjoining sites in the convex hull preserves the support function. -/
theorem support_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) (u : E) :
    support (S ∪ T) (hS.mono Finset.subset_union_left) u = support S hS u := by
  have hc : Convex ℝ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hbound : (S : Set E) ⊆ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    fun _ hx ↦ Finset.le_sup' (fun w : E ↦ ⟪u, w⟫) hx
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hbound h
    · exact convexHull_min hbound hc (hT h)
  · apply Finset.sup'_le
    intro x hx
    exact Finset.le_sup' _ (Finset.mem_union_left T hx)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Adjoining finitely many points in the convex hull preserves mean width. -/
theorem meanWidth_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    meanWidth (S ∪ T) (hS.mono Finset.subset_union_left) = meanWidth S hS := by
  simp only [meanWidth, funext (support_union_of_subset_convexHull hS hT)]

theorem meanWidth_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth (S + T) (hS.add hT) = meanWidth S hS + meanWidth T hT := by
  simp only [meanWidth, support_add S T hS hT, integral_add (integrable_support S hS) (integrable_support T hT),
    mul_add]

/-- Uniform error on unit directions bounds the error in Gaussian mean width. -/
theorem abs_meanWidth_sub_le (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ}
    (hclose : ∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) :
    |meanWidth S hS - meanWidth T hT| ≤
      (Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E) * ε := by
  have pointwise (u : E) : |support S hS u - support T hT u| ≤ ε * ‖u‖ := by
    by_cases hu : u = 0
    · simp [hu, support]
    let w := NormedSpace.normalize u
    have hw : w ∈ sphere (0 : E) 1 := by simp [w, NormedSpace.norm_normalize hu]
    have heq : ‖u‖ • w = u := NormedSpace.norm_smul_normalize u
    calc
      _ = ‖u‖ * |support S hS w - support T hT w| := by
        conv_lhs => rw [← heq]
        rw [support_smul_direction _ _ _ (norm_nonneg u), support_smul_direction _ _ _ (norm_nonneg u),
          ← mul_sub, abs_mul, abs_norm]
      _ ≤ ε * ‖u‖ := (mul_le_mul_of_nonneg_left (hclose w hw) (norm_nonneg u)).trans_eq (mul_comm _ _)
  have integralBound := norm_integral_le_of_norm_le
    (f := fun u ↦ support S hS u - support T hT u)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.const_mul ε)
    (Eventually.of_forall pointwise)
  simp only [Real.norm_eq_abs, integral_const_mul] at integralBound
  rw [meanWidth, meanWidth, ← mul_sub, ← integral_sub (integrable_support S hS) (integrable_support T hT),
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left integralBound (Real.sqrt_nonneg _)).trans_eq (by ring)

end

end DiagonalPrice

/-! ## Additional API -/

open MeasureTheory ProbabilityTheory DiagonalPrice
open scoped Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {S T : Finset E}

theorem W_eq (h : S.Nonempty) : W S = meanWidth S h :=
  dite_eq_left h

@[simp] theorem W_empty : W (∅ : Finset E) = 0 :=
  dite_eq_right Finset.not_nonempty_empty

variable [BorelSpace E]

theorem W_triangle [DecidableEq E] (a b c : E) :
    W {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
  rw [W_eq (Finset.insert_nonempty ..), meanWidth_triangle]

theorem W_pair [DecidableEq E] (a b : E) : W {a, b} = dist a b := by
  rw [W_eq (Finset.insert_nonempty ..), meanWidth_pair]

@[simp] theorem W_singleton (a : E) : W {a} = 0 := by
  classical
  simpa using W_pair a a

theorem W_le_support (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ g, support S hs g ≤ support T ht g) : W S ≤ W T := by
  rw [W_eq hs, W_eq ht]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_support ..) (integrable_support ..) h) (Real.sqrt_nonneg _)

private theorem W_le (hs : S.Nonempty) (h : S ⊆ T) : W S ≤ W T :=
  W_le_support hs (hs.mono h) fun _ =>
    Finset.sup'_le _ _ fun _ hx => Finset.le_sup' _ (h hx)

theorem W_nonneg (S : Finset E) : 0 ≤ W S := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a, ha⟩
  · exact le_of_eq W_empty.symm
  · rw [← W_singleton a]
    exact W_le (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr ha)

theorem W_mono (h : S ⊆ T) : W S ≤ W T := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rw [W_empty]
    exact W_nonneg T
  · exact W_le hs h

variable [dec : DecidableEq E]

theorem W_add (hs : S.Nonempty) (ht : T.Nonempty) : W (S + T) = W S + W T := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rw [W_eq (hs.add ht), W_eq hs, W_eq ht]
  exact meanWidth_add ..

omit [BorelSpace E] in
theorem W_image_smul (S : Finset E) {a : ℝ} (ha : 0 ≤ a) :
    W (S.image (a • ·)) = a * W S := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  · rw [W_eq (hs.image _), W_eq hs]
    exact meanWidth_smul _ _ ha

theorem W_translate (S : Finset E) (a : E) : W (S.image (a + ·)) = W S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  rw [show S.image (a + ·) = {a} + S by
    ext; simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton, exists_eq_left],
    W_add (Finset.singleton_nonempty _) hs, W_singleton, zero_add]

omit [BorelSpace E] in
theorem W_union_of_subset (hs : S.Nonempty)
    (ht : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : W (S ∪ T) = W S := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rw [W_eq (hs.mono Finset.subset_union_left), W_eq hs]
  exact meanWidth_union_of_subset_convexHull _ ht

end OAI.NumberTheory.Transcendence.TensorRate
