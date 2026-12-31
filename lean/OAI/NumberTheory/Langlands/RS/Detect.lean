module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Detect a continuous integrable function by bounded tests
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open MeasureTheory Set Filter Topology

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {f : X → ℝ}

/-- Extend testing from a multiplicative family to all continuous functions
on a compact space. -/
private lemma test_compact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (hf : Integrable f μ) {p : X → Y} (hp : Continuous p)
    (T : Submonoid C(Y, ℝ))
    (sep : ∀ x y : Y, x ≠ y → ∃ g ∈ T, g x ≠ g y)
    (test : ∀ g ∈ T, ∫ x, g (p x) * f x ∂μ = 0) (g : C(Y, ℝ)) :
    ∫ x, g (p x) * f x ∂μ = 0 := by
  have hi (g : C(Y, ℝ)) : Integrable (fun x => g (p x) * f x) μ :=
    hf.bdd_mul (g.continuous.comp hp).aestronglyMeasurable (.of_forall fun x => g.norm_coe_le_norm _)
  have hc : Continuous (fun g : C(Y, ℝ) => ∫ x, g (p x) * f x ∂μ) := by
    refine continuous_iff_continuousAt.mpr fun g₀ => continuousAt_of_dominated
      (.of_forall fun g => (hi g).aestronglyMeasurable)
      ?_ (hf.norm.const_mul (‖g₀‖+1)) (.of_forall fun x => (continuous_eval_const (p x)).continuousAt.mul continuousAt_const)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖g₀‖))] with g hg
    refine .of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((g.norm_coe_le_norm _).trans (le_of_lt hg)) (norm_nonneg _)
  have hg : g ∈ (Algebra.adjoin ℝ (T : Set C(Y, ℝ))).topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints]
    · exact trivial
    · intro x y h
      obtain ⟨b,hb,hne⟩ := sep x y h
      exact ⟨_,⟨b,Algebra.subset_adjoin hb,rfl⟩,hne⟩
  refine (isClosed_eq hc continuous_const).closure_subset_iff.mpr ?_ hg
  intro u hu
  change u ∈ (Algebra.adjoin ℝ (T : Set C(Y, ℝ))).toSubmodule at hu
  change ∫ x, u (p x) * f x ∂μ = 0
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hu
  induction hu using Submodule.span_induction with
  | mem => exact test _ ‹_›
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [ContinuousMap.add_apply, add_mul]
    rw [integral_add (hi x) (hi y), hx, hy, zero_add]
  | smul a x _ hx =>
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, hx, mul_zero]

variable [SigmaCompactSpace X] [μ.IsOpenPosMeasure]

/-- Full testing on a compact space detects a continuous function constant on fibers. -/
private lemma le_zero_compact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (hc : Continuous f) (hf : Integrable f μ) {p : X → Y} (hp : Continuous p)
    (sep : ∀ x y, p x = p y → f x = f y)
    (test : ∀ g : C(Y, ℝ), ∫ x, g (p x) * f x ∂μ = 0) (x : X) :
    f x ≤ 0 := by
  let K := compactCovering X
  let neg (n) := K n ∩ {x | f x ≤ 0}
  let pos (n) := K n ∩ {x | 1 / ((n:ℝ)+1) ≤ f x}
  have neg_c n : IsClosed (p '' neg n) :=
    (((isCompact_compactCovering ..).inter_right (isClosed_le hc continuous_const)).image hp).isClosed
  have pos_c n : IsClosed (p '' pos n) :=
    (((isCompact_compactCovering ..).inter_right (isClosed_le continuous_const hc)).image hp).isClosed
  have dis n : Disjoint (p '' neg n) (p '' pos n) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
    have := hb.2.trans ((sep b a e).le.trans ha.2)
    exact (not_le_of_gt (by positivity)) this
  choose g g0 g1 gb using fun n => exists_continuous_zero_one_of_isClosed (neg_c n) (pos_c n) (dis n)
  have lim : Tendsto (fun n => ∫ x, g n (p x) * f x ∂μ) atTop
      (𝓝 (∫ x, max (f x) 0 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (((g n).continuous.comp hp).mul hc).aestronglyMeasurable) hf.norm
      (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (gb n _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (gb n _).2
    · have ey : ∀ᶠ n in atTop, y ∈ K n := by
        obtain ⟨m,hm⟩ := exists_mem_compactCovering y
        exact (eventually_ge_atTop m).mono fun _ h => compactCovering_subset X h hm
      refine tendsto_const_nhds.congr' ?_
      rcases le_or_gt (f y) 0 with h|h
      · filter_upwards [ey] with n hn
        rw [g0 n ⟨y,⟨hn,h⟩,rfl⟩, Pi.zero_apply, zero_mul, max_eq_right h]
      · filter_upwards [ey, tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)] with n hn hn'
        rw [g1 n ⟨y,⟨hn,le_of_lt hn'⟩,rfl⟩, Pi.one_apply, one_mul, max_eq_left h.le]
  simp only [test] at lim
  by_contra! h
  exact (integral_pos_of_integrable_nonneg_nonzero (x := x) (hc.max continuous_const)
    (hf.sup (integrable_zero ..)) (fun _ => le_max_right _ _) (ne_of_gt (lt_max_of_lt_left h))).ne'
    (tendsto_nhds_unique lim tendsto_const_nhds)

/-- A multiplicative family of bounded continuous real tests separating distinct
values detects a continuous integrable function on a σ-compact space. -/
public lemma zero_of_tests
    (T : Submonoid (X → ℝ))
    (hc : Continuous f) (hf : Integrable f μ)
    (ct : ∀ t ∈ T, Continuous t)
    (bd : ∀ t ∈ T, ∃ M, ∀ x, ‖t x‖ ≤ M)
    (sep : ∀ x y, (∀ t ∈ T, t x = t y) → f x = f y)
    (test : ∀ t ∈ T, ∫ x, t x * f x ∂μ = 0) (x : X) :
    f x = 0 := by
  choose M hm using fun t : T => bd t t.2
  let Y := ∀ t : T, Set.Icc (-M t) (M t)
  let p (x) : Y := fun t => ⟨t.val x, abs_le.mp (by simpa using hm t x)⟩
  have hp : Continuous p := continuous_pi fun t => (ct t.val t.2).subtype_mk _
  let S : Submonoid C(Y, ℝ) := {
    carrier := {g | g ∘ p ∈ T}
    one_mem' := T.one_mem
    mul_mem' := T.mul_mem }
  have ssep (y y' : Y) (hne : y ≠ y') : ∃ g ∈ S, g y ≠ g y' := by
    obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
    exact ⟨⟨fun z => (z t).val, (continuous_apply t).subtype_val⟩, t.2, fun e => ht (Subtype.ext e)⟩
  have psep (x y) (e : p x = p y) : f x = f y :=
    sep x y fun t ht => congrArg Subtype.val (congrFun e ⟨t,ht⟩)
  have full := test_compact hf hp S ssep fun _ h => test _ h
  refine le_antisymm (le_zero_compact hc hf hp psep full x) (neg_nonpos.mp ?_)
  exact le_zero_compact hc.neg hf.neg hp (fun x y e => congrArg Neg.neg (psep x y e))
    (fun g => by simp only [Pi.neg_apply, mul_neg, integral_neg, full, neg_zero]) x

end OAI.NumberTheory.Langlands.RS
