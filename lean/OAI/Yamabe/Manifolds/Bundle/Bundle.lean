module

public import OAI.Yamabe.Manifolds.Bundle.BundleMetric
public import OAI.Yamabe.Manifolds.Gram.Smooth
import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

/-!
# Metrics on vector bundles

Local operations on `P.SmoothFiberMetricWithin`. These do not require the bundle to be good.
In particular fixing a (not necessarily orthonormal) frame identifies
the predicate with Manifolds smoothness into the space of bilinear forms,
plus symmetry and positivity.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds.Bundle

open Filter Topology Set
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
variable {X Y : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P : VectorBundle X E} {Q : VectorBundle X F} {g g' : X → Gram E} {h : X → Gram F}
  {n m : ℕ∞} {s t : Set X} {x : X}

namespace SmoothFiberMetricWithin
variable (hg : P.SmoothFiberMetricWithin n g s x)
include hg

lemma smoothSectionWithin : P.gram.SmoothSectionWithin n g s x := hg.1

lemma eventually_isGram_insert : ∀ᶠ y in 𝓝[insert x s] x, IsGram (g y) := hg.2

lemma eventually_isGram : ∀ᶠ y in 𝓝[s] x, IsGram (g y) :=
  hg.2.filter_mono (nhdsWithin_mono _ (subset_insert _ _))

lemma isGram : IsGram (g x) := hg.2.self_of_nhdsWithin (mem_insert _ _)

lemma smoothWithin : SmoothWithin n (fun y ↦ (P.gram.frame x y).symm (g y)) s x :=
    hg.smoothSectionWithin

lemma of_le (hm : m ≤ n) : P.SmoothFiberMetricWithin m g s x := ⟨hg.smoothWithin.of_le hm, hg.2⟩

lemma insert_self : P.SmoothFiberMetricWithin n g (insert x s) x :=
  ⟨hg.smoothWithin.insert_self, by rw [insert_idem]; exact hg.2⟩

lemma mono_of_mem_nhdsWithin (hst : s ∈ 𝓝[t] x) : P.SmoothFiberMetricWithin n g t x := by
  refine ⟨hg.smoothWithin.mono_of_mem_nhdsWithin hst, hg.2.filter_mono ?_⟩
  rw [nhdsWithin_insert, nhdsWithin_insert]
  exact sup_le_sup le_rfl (nhdsWithin_le_of_mem hst)

lemma mono (ht : t ⊆ s) : P.SmoothFiberMetricWithin n g t x :=
  hg.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin ht)

lemma smoothFiberMetricAt (hs : s ∈ 𝓝 x) : P.SmoothFiberMetricAt n g x :=
  hg.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)

lemma congr_of_eventuallyEq_insert (he : g' =ᶠ[𝓝[insert x s] x] g) :
    P.SmoothFiberMetricWithin n g' s x := by
  constructor
  · exact hg.smoothWithin.congr_of_eventuallyEq_insert (he.mono fun _ h ↦ congrArg _ h)
  · filter_upwards [hg.2, he] with y h e using e.symm ▸ h

lemma congr_of_eventuallyEq (he : g' =ᶠ[𝓝[s] x] g) (hx : g' x = g x) :
    P.SmoothFiberMetricWithin n g' s x :=
  hg.congr_of_eventuallyEq_insert (by
    rw [nhdsWithin_insert, EventuallyEq, eventually_sup]
    exact ⟨hx, he⟩)

lemma congr (he : EqOn g' g s) (hx : g' x = g x) :
    P.SmoothFiberMetricWithin n g' s x :=
  hg.congr_of_eventuallyEq (eventually_mem_nhdsWithin.mono he) hx

lemma congr_of_mem (he : EqOn g' g s) (hx : x ∈ s) :
    P.SmoothFiberMetricWithin n g' s x :=
  hg.congr he (he hx)

end SmoothFiberMetricWithin

lemma SmoothFiberMetricWithin.comp' {f : Y → X} {y : Y} {u : Set Y}
    (hg : P.SmoothFiberMetricWithin n g s (f y))
    (hf : SmoothWithin n f u y) (hus : ∀ᶠ z in 𝓝[u] y, f z ∈ s) :
    (P.pull f).SmoothFiberMetricWithin n (g ∘ f) u y := by
  refine ⟨hg.smoothWithin.comp' hf hus, ?_⟩
  rw [nhdsWithin_insert, eventually_sup]
  exact ⟨hg.isGram, (tendsto_nhdsWithin_iff.mpr
    ⟨hf.continuousWithinAt, hus⟩).eventually hg.eventually_isGram⟩

lemma SmoothFiberMetricWithin.comp {f : Y → X} {y : Y} {u : Set Y}
    (hg : P.SmoothFiberMetricWithin n g s (f y))
    (hf : SmoothWithin n f u y) (hus : MapsTo f u s) :
    (P.pull f).SmoothFiberMetricWithin n (g ∘ f) u y :=
  hg.comp' hf (eventually_mem_nhdsWithin.mono hus)

lemma SmoothFiberMetricAt.smoothSectionAt (hg : P.SmoothFiberMetricAt n g x) :
    P.gram.SmoothSectionAt n g x := hg.1
lemma SmoothFiberMetricAt.smoothFiberMetricWithin (hg : P.SmoothFiberMetricAt n g x) :
    P.SmoothFiberMetricWithin n g s x := hg.mono (subset_univ _)
lemma SmoothFiberMetricOn.smoothSectionOn (hg : P.SmoothFiberMetricOn n g s) : P.gram.SmoothSectionOn n g s := fun x hx ↦ (hg x hx).1
lemma SmoothFiberMetricOn.smoothFiberMetricWithin (hg : P.SmoothFiberMetricOn n g s)
    (hx : x ∈ s) : P.SmoothFiberMetricWithin n g s x := hg x hx

lemma SmoothFiberMetricOn.mono (hg : P.SmoothFiberMetricOn n g s) (ht : t ⊆ s) :
    P.SmoothFiberMetricOn n g t :=
  fun _ hx ↦ (hg _ (ht hx)).mono ht

namespace SmoothFiberMetric
variable (hg : P.SmoothFiberMetric n g)
include hg

lemma smoothFiberMetricAt : P.SmoothFiberMetricAt n g x := hg x
lemma smoothFiberMetricWithin : P.SmoothFiberMetricWithin n g s x :=
    hg.smoothFiberMetricAt.smoothFiberMetricWithin
lemma smoothFiberMetricOn : P.SmoothFiberMetricOn n g s := fun _ _ ↦ hg.smoothFiberMetricWithin
lemma smoothSection : P.gram.SmoothSection n g := fun _ ↦ hg.smoothFiberMetricAt.smoothSectionAt
lemma isGram (x : X) : IsGram (g x) := hg.smoothFiberMetricAt.isGram
lemma of_le (hm : m ≤ n) : P.SmoothFiberMetric m g := fun _ ↦ hg.smoothFiberMetricAt.of_le hm

end SmoothFiberMetric

lemma smoothFiberMetricOn_iff :
    P.SmoothFiberMetricOn n g s ↔ P.gram.SmoothSectionOn n g s ∧ ∀ x ∈ s, IsGram (g x) := by
  refine ⟨fun h ↦ ⟨h.smoothSectionOn, fun x hx ↦ (h x hx).isGram⟩, ?_⟩
  rintro ⟨hv, hi⟩ x hx
  refine ⟨hv x hx, ?_⟩
  rw [insert_eq_of_mem hx]
  exact eventually_mem_nhdsWithin.mono hi

lemma smoothFiberMetric_iff : P.SmoothFiberMetric n g ↔ P.gram.SmoothSection n g ∧ ∀ x, IsGram
    (g x) :=
  ⟨fun h ↦ ⟨h.smoothSection, h.isGram⟩, fun ⟨hv, hi⟩ x ↦ ⟨hv x, .of_forall hi⟩⟩

omit [TopologicalSpace X] [Space X] in
lemma isGramIso_frame (P : VectorBundle X E) (x y : X) (g : Gram E) :
    IsGramIso ((P.gram.frame x y).symm g) g (P.frame x y) :=
  ⟨ContinuousLinearMap.isInvertible_equiv, fun _ _ ↦ rfl⟩

omit [TopologicalSpace X] [Space X] in
lemma frame_symm_gram (P : VectorBundle X E) (x y : X) (g : Gram E) :
    (P.gram.frame x y).symm g = g.pull (P.frame x y) :=
  (P.isGramIso_frame x y g).pull_eq.symm

lemma smoothFiberMetricWithin_of_symm [FiniteDimensional ℝ E]
    (hv : P.gram.SmoothSectionWithin n g s x)
    (hi : IsGram (g x))
    (hs : ∀ᶠ y in 𝓝[s] x, ∀ a b, g y a b = g y b a) :
    P.SmoothFiberMetricWithin n g s x := by
  refine ⟨hv, ?_⟩
  rw [nhdsWithin_insert, eventually_sup]
  refine ⟨hi, ?_⟩
  have hx := (P.isGramIso_frame x x _).isGram_of_target hi
  have hc := SmoothWithin.continuousWithinAt hv
  filter_upwards [hc.eventually hx.near_pos, hs] with y hp h
  have hy := P.isGramIso_frame x y (g y)
  refine hy.isGram_iff.mp ⟨fun a b ↦ ?_, fun {a} ↦ hp a⟩
  rw [← hy.map, ← hy.map]
  exact h _ _

lemma smoothFiberMetricWithin_of_invariant {g : Gram E} (hi : IsGram g)
    (hp : ∀ᶠ y in 𝓝[insert x s] x, ∀ a b, g (P.frame x y a) (P.frame x y b) = g a b) :
    P.SmoothFiberMetricWithin n (fun _ ↦ g) s x := by
  refine ⟨?_, .of_forall fun _ ↦ hi⟩
  refine (smoothWithin_const (y := g)).congr_of_eventuallyEq_insert ?_
  filter_upwards [hp] with y h
  ext a b
  exact h a b

lemma smoothFiberMetricWithin_const {g : Gram E} (hi : IsGram g) :
    (1 : VectorBundle X E).SmoothFiberMetricWithin n (fun _ ↦ g) s x :=
  smoothFiberMetricWithin_of_invariant hi (.of_forall fun _ _ _ ↦ rfl)

namespace SmoothFiberMetricWithin
variable (hg : P.SmoothFiberMetricWithin n g s x)
include hg

@[jet] lemma add (hg' : P.SmoothFiberMetricWithin n g' s x) : P.SmoothFiberMetricWithin n (fun y ↦ g y + g' y) s x := by
  constructor
  · unfold SmoothSectionWithin
    simp only [map_add]
    exact hg.smoothWithin.add hg'.smoothWithin
  · filter_upwards [hg.2, hg'.2] with y h h' using h.add h'

@[jet] lemma smul {f : X → ℝ} (hf : SmoothWithin n f s x) (hp : 0 < f x) :
    P.SmoothFiberMetricWithin n (fun y ↦ f y • g y) s x := by
  constructor
  · unfold SmoothSectionWithin
    simp only [map_smul]
    exact hf.smul hg.smoothWithin
  · filter_upwards [hg.2, hf.insert_self.continuousWithinAt.eventually (lt_mem_nhds hp)]
      with y h p using h.smul p

lemma mix (hg' : P.SmoothFiberMetricWithin n g' s x) {f : X → ℝ} (hf : SmoothWithin n f s x)
    (hi : ∀ᶠ y in 𝓝[insert x s] x, f y ∈ Icc 0 1) :
    P.SmoothFiberMetricWithin n (fun y ↦ (1 - f y) • g y + f y • g' y) s x := by
  constructor
  · unfold SmoothSectionWithin
    simp only [map_add, map_smul]
    exact ((smoothWithin_const.sub hf).smul hg.smoothWithin).add (hf.smul hg'.smoothWithin)
  · filter_upwards [hg.2, hg'.2, hi] with y h h' he using h.mix h' he

end SmoothFiberMetricWithin

lemma SmoothSectionWithin.gram_pull (hh : Q.gram.SmoothSectionWithin n h s x)
    {A : X → E →L[ℝ] F} (ha : (P.hom Q).SmoothSectionWithin n A s x) :
    P.gram.SmoothSectionWithin n (fun y ↦ (h y).pull (A y)) s x := by
  unfold SmoothSectionWithin at *
  refine ((Smooth.of_contDiff Gram.contDiff_pull).comp_smoothWithin (ha.prodMk hh)).congr_of_insert ?_
  intro y _
  ext a b
  change h y (A y (P.frame x y a)) (A y (P.frame x y b)) =
    h y (Q.frame x y ((Q.frame x y).symm (A y (P.frame x y a))))
      (Q.frame x y ((Q.frame x y).symm (A y (P.frame x y b))))
  simp only [ContinuousLinearEquiv.apply_symm_apply]

lemma SmoothFiberMetricWithin.pull [FiniteDimensional ℝ E] (hh : Q.SmoothFiberMetricWithin n h s x)
    {A : X → E →L[ℝ] F} (ha : (P.hom Q).SmoothSectionWithin n A s x) (hi : Function.Injective (A x)) :
    P.SmoothFiberMetricWithin n (fun y ↦ (h y).pull (A y)) s x :=
  smoothFiberMetricWithin_of_symm (hh.smoothSectionWithin.gram_pull ha) (hh.isGram.pull hi)
    (hh.eventually_isGram.mono fun _ h _ _ ↦ h.symm _ _)

open ContinuousLinearMap in
@[jet] lemma SmoothFiberMetricWithin.cross (hg : P.SmoothFiberMetricWithin n g s x) (hh : Q.SmoothFiberMetricWithin n h s x) :
    (P.sum Q).SmoothFiberMetricWithin n (fun y ↦ (g y).cross (h y)) s x := by
  constructor
  · have hs := ((Smooth.of_contDiff Gram.contDiff_pull).comp_smoothWithin
      ((smoothWithin_const (y := fst ℝ E F)).prodMk hg.smoothWithin)).add
      ((Smooth.of_contDiff Gram.contDiff_pull).comp_smoothWithin
        ((smoothWithin_const (y := snd ℝ E F)).prodMk hh.smoothWithin))
    exact hs
  · filter_upwards [hg.2, hh.2] with y hg hh using hg.cross hh

private lemma analytic_post {f : X → E} {A : E → F} (hf : SmoothWithin n f s x)
    (ha : ContDiffAt ℝ ⊤ A (f x)) : SmoothWithin n (fun y ↦ A (f y)) s x :=
  (SmoothAt.of_eventually_contDiffAt ((ha.eventually (by simp)).mono
      fun _ h ↦ h.of_le le_top)).comp_smoothWithin hf

omit [TopologicalSpace X] [Space X] in
private lemma frame_hom_apply_frame (P : VectorBundle X E) (Q : VectorBundle X F) (x y : X)
    (A : E →L[ℝ] F) (a : E) :
    (P.hom Q).frame x y A (P.frame x y a) = Q.frame x y (A a) := by
  change Q.frame x y (A ((P.frame x y).symm _)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

private lemma smoothSectionWithin_hom_of_sq {A B : X → E →L[ℝ] F}
    (hb : SmoothWithin n B s x)
    (he : ∀ᶠ y in 𝓝[insert x s] x, ∀ a, A y (P.frame x y a) = Q.frame x y (B y a)) :
    (P.hom Q).SmoothSectionWithin n A s x := by
  refine hb.congr_of_eventuallyEq_insert (he.mono fun y h ↦ ?_)
  ext a
  exact (Q.frame x y).symm_apply_eq.mpr (h a)

lemma SmoothFiberMetricWithin.isGram_frame (hg : P.SmoothFiberMetricWithin n g s x) :
    IsGram ((P.gram.frame x x).symm (g x)) :=
  (P.isGramIso_frame x x _).isGram_of_target hg.isGram

lemma SmoothFiberMetricWithin.eventually_isGram_frame (hg : P.SmoothFiberMetricWithin n g s x) :
    ∀ᶠ y in 𝓝[insert x s] x, IsGram ((P.gram.frame x y).symm (g y)) :=
  hg.2.mono fun _ ↦ (P.isGramIso_frame _ _ _).isGram_of_target

namespace SmoothFiberMetricWithin
variable [FiniteDimensional ℝ E] (hg : P.SmoothFiberMetricWithin n g s x)
include hg

lemma sharp : (P.dual.hom P).SmoothSectionWithin n (fun y ↦ (g y).inverse) s x := by
  refine smoothSectionWithin_hom_of_sq (analytic_post hg.smoothWithin hg.isGram_frame.contDiffAt_inverse) ?_
  filter_upwards [hg.eventually_isGram_frame] with y h l
  exact (P.isGramIso_frame _ _ _).sharp_natural h (frame_hom_apply_frame P 1 x y l)

@[jet] lemma hom (hh : Q.SmoothFiberMetricWithin n h s x) :
    (P.hom Q).SmoothFiberMetricWithin n (fun y ↦ (g y).hom (h y)) s x := by
  constructor
  · refine (analytic_post (hg.smoothWithin.prodMk hh.smoothWithin)
      (hg.isGram_frame.contDiffAt_hom _)).congr_of_eventuallyEq_insert ?_
    filter_upwards [hg.eventually_isGram_frame] with y hy
    ext A B
    exact ((P.isGramIso_frame x y _).arrowCongr (Q.isGramIso_frame x y _) hy).map A B
  · filter_upwards [hg.2, hh.2] with y hg hh using hg.hom hh

@[jet] lemma dual : P.dual.SmoothFiberMetricWithin n (fun y ↦ (g y).dual) s x :=
  hg.hom (smoothFiberMetricWithin_const (.std ℝ))

@[jet] lemma adjoint (hh : Q.SmoothFiberMetricWithin n h s x) :
    ((P.hom Q).hom (Q.hom P)).SmoothSectionWithin n (fun y ↦ (g y).adj (h y)) s x := by
  refine smoothSectionWithin_hom_of_sq (analytic_post (hg.smoothWithin.prodMk hh.smoothWithin) (hg.isGram_frame.contDiffAt_adj _)) ?_
  filter_upwards [hg.eventually_isGram_frame] with y hy A
  ext z
  obtain ⟨z, rfl⟩ := (Q.frame x y).surjective z
  rw [frame_hom_apply_frame]
  exact (P.isGramIso_frame _ _ _).adj_natural hy (Q.isGramIso_frame _ _ _)
    (frame_hom_apply_frame P Q x y A) z

@[jet] lemma trace (Q : VectorBundle X F) :
    ((P.hom (P.hom Q)).hom Q).SmoothSectionWithin n (fun y ↦ (g y).trace) s x := by
  refine smoothSectionWithin_hom_of_sq (analytic_post hg.smoothWithin hg.isGram_frame.contDiffAt_trace) ?_
  filter_upwards [hg.eventually_isGram_frame] with y hy A
  refine (P.isGramIso_frame _ _ _).trace_natural hy (D := (Q.frame x y).toContinuousLinearMap) ?_
  intro a
  change (P.hom (P.hom Q)).frame x y A (P.frame x y a) (P.frame x y a) = _
  rw [frame_hom_apply_frame, frame_hom_apply_frame]
  rfl

@[jet] lemma transport (hg' : P.SmoothFiberMetricWithin n g' s x) :
    (P.hom P).SmoothSectionWithin n (fun y ↦ (g y).transport (g' y)) s x := by
  obtain ⟨f, hf, he⟩ := hg.isGram_frame.smooth_transport hg'.isGram_frame
  have hp := hg.smoothWithin.prodMk hg'.smoothWithin
  refine smoothSectionWithin_hom_of_sq (analytic_post hp hf) ?_
  filter_upwards [hp.insert_self.continuousWithinAt.eventually he,
    hg.eventually_isGram_frame, hg'.eventually_isGram_frame] with y he hg hg' a
  rw [← he hg hg']
  exact (P.isGramIso_frame x y _).transport_natural (P.isGramIso_frame x y _) hg hg' a

lemma dominates (hv : P.gram.SmoothSectionWithin m g' s x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝[insert x s] x, ∀ a, g' y a a ≤ C * g y a a := by
  let k := fun y ↦ (P.gram.frame x y).symm (g y)
  let l := fun y ↦ (P.gram.frame x y).symm (g' y)
  have hi : ContinuousAt ContinuousLinearMap.inverse (k x) :=
    (hg.isGram_frame.contDiffAt_inverse (n := 0)).continuousAt
  have hv' : SmoothWithin m l s x := hv
  have hc : ContinuousWithinAt (fun y ↦ ‖l y‖ * ‖(k y).inverse‖) (insert x s) x :=
    hv'.insert_self.continuousWithinAt.norm.mul
      (hi.comp_continuousWithinAt hg.smoothWithin.insert_self.continuousWithinAt).norm
  obtain ⟨C, hC⟩ := exists_gt (max 1 (‖l x‖ * ‖(k x).inverse‖))
  obtain ⟨hC1, hC⟩ := max_lt_iff.mp hC
  refine ⟨C, hC1.le, ?_⟩
  filter_upwards [hg.eventually_isGram_frame, hc.eventually (gt_mem_nhds hC)] with y hk h a
  obtain ⟨a, rfl⟩ := (P.frame x y).surjective a
  change l y a a ≤ C * k y a a
  refine ((l y).self_le a).trans ?_
  refine (mul_le_mul_of_nonneg_left (hk.norm_sq_le a) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt h) (hk.nonneg _)

end SmoothFiberMetricWithin

lemma SmoothFiberMetricOn.dominates [FiniteDimensional ℝ E] (hg : P.SmoothFiberMetricOn n g s)
    (hv : P.gram.SmoothSectionOn m g' s)
    (hs : IsCompact s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ s, ∀ a, g' y a a ≤ C * g y a a := by
  have hi : ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ s, y ∈ s → ∀ a, g' y a a ≤ C * g y a a := by
    refine hs.induction_on (p := fun t ↦ ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ t, y ∈ s →
      ∀ a, g' y a a ≤ C * g y a a)
      ⟨1, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro _ _ h ⟨C, h1, hC⟩
      exact ⟨C, h1, fun _ hy ↦ hC _ (h hy)⟩
    · rintro _ _ ⟨C, h1, hC⟩ ⟨D, _, hD⟩
      refine ⟨max C D, le_max_of_le_left h1, fun y hy hs a ↦ ?_⟩
      have hp := (hg y hs).isGram.nonneg a
      exact hy.elim
        (fun h ↦ (hC y h hs a).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp))
        (fun h ↦ (hD y h hs a).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp))
    · intro x hx
      obtain ⟨C, h1, hC⟩ := (hg x hx).dominates (hv x hx)
      rw [insert_eq_of_mem hx] at hC
      exact ⟨_, hC, C, h1, fun _ h _ ↦ h⟩
  obtain ⟨C, h1, hC⟩ := hi
  exact ⟨C, h1, fun y hy ↦ hC y hy hy⟩

end Yamabe.Manifolds.Bundle

end

end

end OAI
