module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Smooth parameter dependence of integrals over compact intervals

Tools for constructing smooth primitives, notably the homotopy formula.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open MeasureTheory

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {x : E} {f : ℝ → E → F}

lemma eventually_on_fiber {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hK : IsCompact K) {P : Y × X → Prop}
    (h : ∀ y ∈ K, ∀ᶠ p in 𝓝 (y,x), P p) :
    ∀ᶠ x' in 𝓝 x, ∀ y ∈ K, P (y,x') := by
  have hp : K ×ˢ {x} ⊆ interior {p | P p} := by
    rintro ⟨y,x⟩ ⟨hy, hx⟩
    obtain rfl : x = _ := hx
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨u,v, -, ov, hu, hv, hsub⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior hp
  exact Filter.eventually_of_mem (ov.mem_nhds (hv rfl))
    fun x hx y hy => interior_subset (hsub ⟨hu hy, hx⟩)

open Function (uncurry)

omit [NormedSpace ℝ F] in
lemma intervalIntegrable_of_continuousAt_fiber {X : Type*} [TopologicalSpace X]
    {x : X} {f : ℝ → X → F}
    (h : ∀ t ∈ uIcc a b, ContinuousAt (uncurry f) (t,x)) :
    IntervalIntegrable (fun t => f t x) volume a b :=
  ContinuousOn.intervalIntegrable fun t ht =>
    ((h t ht).comp (f:=fun t => (t,x)) (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt

lemma contDiffAt_uncurry_fderiv {t : ℝ} {n m : WithTop ℕ∞}
    (h : ContDiffAt ℝ n (uncurry f) (t,x)) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (uncurry fun t => fderiv ℝ (f t)) (t,x) :=
  (show ContDiffAt ℝ n (uncurry (fun p : ℝ × E => f p.1)) ((t,x), x)
    from h.comp (f:=fun p : (ℝ × E) × E => (p.1.1,p.2)) ((t,x),x) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)).fderiv contDiffAt_snd hm

lemma hasFDerivAt_intervalIntegral
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry f) (t,x)) :
    HasFDerivAt (fun x => ∫ t in a..b, f t x)
      (∫ t in a..b, fderiv ℝ (f t) x) x := by
  have h' : ∀ t ∈ uIcc a b, ContinuousAt (uncurry fun t => fderiv ℝ (f t)) (t,x) :=
    fun t ht => (contDiffAt_uncurry_fderiv (h t ht) (m:=0) (by simp)).continuousAt
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (f:=fun t => fderiv ℝ (f t) x)
    (fun t ht => ((h' t ht).comp (f:=fun t => (t,x)) (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt)
  have ev := eventually_on_fiber isCompact_uIcc (fun t ht =>
    ((h t ht).eventually (by simp)).and
      ((h' t ht).norm.eventually (gt_mem_nhds ((hC t ht).trans_lt (lt_add_one C)))))
  have hf : ∀ᶠ x in 𝓝 x, IntervalIntegrable (fun t => f t x) volume a b := by
    filter_upwards [ev] with x hx
    exact intervalIntegrable_of_continuousAt_fiber fun t ht => (hx t ht).1.continuousAt
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => f t x) (F' := fun x t => fderiv ℝ (f t) x)
    (bound := fun _ => C+1) ev ?_ hf.self_of_nhds ?_ ?_ intervalIntegrable_const ?_
  · exact hf.mono fun _ hi => (intervalIntegrable_iff.mp hi).aestronglyMeasurable
  · exact (intervalIntegrable_iff.mp
      (intervalIntegrable_of_continuousAt_fiber h')).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht x hx => (hx t (uIoc_subset_uIcc ht)).2.le
  · refine Eventually.of_forall fun t ht x hx => ?_
    exact (((hx t (uIoc_subset_uIcc ht)).1.comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero).hasFDerivAt

private lemma eventually_integral_deriv
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (uncurry f) (t,x)) :
    ∀ᶠ x in 𝓝 x, HasFDerivAt (fun x => ∫ t in a..b, f t x)
      (∫ t in a..b, fderiv ℝ (f t) x) x := by
  filter_upwards [eventually_on_fiber isCompact_uIcc fun t ht =>
    ((h t ht).of_le (show 1 ≤ _ by simp)).eventually (by simp)] with x hx
  exact hasFDerivAt_intervalIntegral hx

private lemma integral_smooth_step (n : ℕ)
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (uncurry f) (t,x))
    (ih : (∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (uncurry fun t => fderiv ℝ (f t)) (t,x)) →
      ContDiffAt ℝ n (fun x => ∫ t in a..b, fderiv ℝ (f t) x) x) :
    ContDiffAt ℝ (n+1) (fun x => ∫ t in a..b, f t x) x := by
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨_, ⟨_, eventually_integral_deriv h, fun _ hx => hx⟩, ih fun t ht => ?_⟩
  exact contDiffAt_uncurry_fderiv (h t ht) (by simp)

private lemma integral_smooth_aux (n : ℕ)
    {G : Type (max u v)} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → E → G}
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (uncurry g) (t,x)) :
    ContDiffAt ℝ n (fun x => ∫ t in a..b, g t x) x := by
  induction n generalizing G with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨_, eventually_integral_deriv h, fun _ hx =>
      (HasFDerivAt.continuousAt hx).continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    exact integral_smooth_step n h ih

lemma contDiffAt_intervalIntegral
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (uncurry f) (t,x)) :
    ContDiffAt ℝ ∞ (fun x => ∫ t in a..b, f t x) x := by
  rw [contDiffAt_infty]
  intro n
  exact (integral_smooth_step n h (integral_smooth_aux n)).of_le (le_self_add)

end OAI.NumberTheory.Transcendence.Analytic
