module

public import OAI.Yamabe.Manifolds.Bundle.OrthogonalAction
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Bundle

namespace OAI

/-!
# Regularity of metrics and solder fields
-/

public section

noncomputable section
namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m n : ℕ∞}
  {x : X} {s : Set X}
  {t : Set Y} {f : X → Y}

namespace Riemannian

lemma pullWithin_apply (f : X → Y) (s : Set X) (g : Riemannian Y) (x : X) (u v : E) :
    pullWithin f s g x u v = g (f x) (diffWithin f s x u) (diffWithin f s x v) := rfl

lemma cross_apply (g : Riemannian X) (h : Riemannian Y) (x : X × Y) (u v : E × F) :
    g.cross h x u v = g x.1 u.1 v.1 + h x.2 u.2 v.2 := rfl

lemma pullWithin_iso {h : Riemannian Y} (hi : (diffWithin f s x).IsInvertible) :
    IsGramIso (h.pullWithin f s x) (h (f x)) (diffWithin f s x) :=
  ⟨hi, fun _ _ => rfl⟩

lemma pullWithin_id [RegularModel X 1] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (g : Riemannian X) :
    pullWithin id s g x = g x := by
  ext
  rw [pullWithin_apply, diffWithin_id hx hs]
  rfl

lemma pullWithin_comp
    {Z : Type*} [TopologicalSpace Z] [Space Z]
    {H : Type*} [Model Z H] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [RegularModel X 1] [RegularModel Y 1] [RegularModel Z 1] {g : Y → Z}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hg : SmoothWithin 1 g t (f x)) (hf : SmoothWithin 1 f s x)
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) (h : Riemannian Z) :
    pullWithin (g ∘ f) s h x = pullWithin f s (pullWithin g t h) x := by
  ext
  rw [pullWithin_apply, diffWithin_comp' hx hs hg hf hm]
  rfl

end Riemannian

lemma OrthogonalAction.smoothFiberMetric {G : Type*} [Group G] [TopologicalSpace G] [Space G]
    (P : Bundle X G)
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [OrthogonalAction G V] :
    (P.push (OrthogonalAction.rot G V)).SmoothFiberMetric n (fun _ => Gram.std V) :=
  fun x => Bundle.smoothFiberMetricWithin_of_invariant (.std V)
    (.of_forall fun y u v => OrthogonalAction.iso (P.frame x y) u v)

namespace Solder

variable {V : Type*} [NormedAddCommGroup V]

section Vector

variable [NormedSpace ℝ V] {P : VectorBundle X V} {θ σ : Solder X V}

lemma pullWithin_apply (f : X → Y) (s : Set X) (θ : Solder Y V) (x : X) (v : E) :
    pullWithin f s θ x v = θ (f x) (diffWithin f s x v) := rfl

lemma RegularWithin.smoothSectionWithin (h : θ.RegularWithin P n s x) :
    ((tangentBundle X).hom P).SmoothSectionWithin n θ s x := h.1

lemma RegularWithin.isInvertible (h : θ.RegularWithin P n s x) : (θ x).IsInvertible :=
  h.2.self_of_nhdsWithin (mem_insert _ _)

lemma RegularWithin.of_le (h : θ.RegularWithin P n s x) (hm : m ≤ n) : θ.RegularWithin P m s x :=
  ⟨h.smoothSectionWithin.of_le hm, h.2⟩

lemma RegularWithin.mono_of_mem_nhdsWithin (h : θ.RegularWithin P n s x) {r : Set X}
    (hrs : s ∈ 𝓝[r] x) :
    θ.RegularWithin P n r x := by
  refine ⟨h.smoothSectionWithin.mono_of_mem_nhdsWithin hrs, h.2.filter_mono ?_⟩
  rw [nhdsWithin_insert, nhdsWithin_insert]
  exact sup_le_sup le_rfl (nhdsWithin_le_of_mem hrs)

lemma RegularWithin.mono (h : θ.RegularWithin P n s x) {r : Set X} (hrs : r ⊆ s) :
    θ.RegularWithin P n r x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin hrs)

lemma RegularWithin.congr_of_eventuallyEq (h : θ.RegularWithin P n s x)
    (he : σ =ᶠ[𝓝[s] x] θ) (hx : σ x = θ x) :
    σ.RegularWithin P n s x := by
  refine ⟨h.smoothSectionWithin.congr_of_eventuallyEq he hx, ?_⟩
  have he' : ∀ᶠ y in 𝓝[insert x s] x, σ y = θ y := by
    rw [nhdsWithin_insert, eventually_sup, eventually_pure]
    exact ⟨hx, he⟩
  filter_upwards [he', h.2] with y e hi
  simpa only [e]

lemma RegularWithin.congr_of_eventuallyEq_of_mem (h : θ.RegularWithin P n s x)
    (he : σ =ᶠ[𝓝[s] x] θ) (hx : x ∈ s) : σ.RegularWithin P n s x :=
  h.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)

lemma RegularWithin.regularAt (h : θ.RegularWithin P n s x) (hs : s ∈ 𝓝 x) : θ.RegularAt P n x :=
  h.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)

lemma RegularAt.regularWithin (h : θ.RegularAt P n x) : θ.RegularWithin P n s x :=
  RegularWithin.mono h (subset_univ _)

lemma RegularAt.congr_of_eventuallyEq (h : θ.RegularAt P n x)
    (he : σ =ᶠ[𝓝 x] θ) : σ.RegularAt P n x :=
  RegularWithin.congr_of_eventuallyEq_of_mem h (he.filter_mono nhdsWithin_le_nhds) (mem_univ _)

lemma RegularOn.mono (h : θ.RegularOn P n s) {r : Set X} (hrs : r ⊆ s) :
    θ.RegularOn P n r :=
  fun y hy => (h y (hrs hy)).mono hrs

lemma Regular.regularOn (h : θ.Regular P n) : θ.RegularOn P n s :=
  fun y _ => (h y).regularWithin

lemma Regular.isInvertible (h : θ.Regular P n) (x : X) : (θ x).IsInvertible :=
  (h x).isInvertible

lemma Regular.smoothSection (h : θ.Regular P n) : ((tangentBundle X).hom P).SmoothSection n θ :=
  fun x => (h x).smoothSectionWithin

lemma Regular.of_le (h : θ.Regular P n) (hm : m ≤ n) : θ.Regular P m :=
  fun x => (h x).of_le hm

lemma regularWithin_of_invertible [CompleteSpace E]
    (h : ((tangentBundle X).hom P).SmoothSectionWithin n θ s x) (hi : (θ x).IsInvertible) :
    θ.RegularWithin P n s x :=
  ⟨h, h.insert_self.eventually_isInvertible hi⟩

lemma RegularWithin.eventually [RegularModel X ⊤] [CompleteSpace E]
    (h : θ.RegularWithin P n s x) (hP : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[s] x, θ.RegularWithin P n s y := by
  have hi : ∀ᶠ y in 𝓝[s] x, (θ y).IsInvertible :=
    h.2.filter_mono (nhdsWithin_mono _ (subset_insert _ _))
  filter_upwards [h.smoothSectionWithin.eventually ((regular_tangentBundle X).regularWithin.hom hP), hi] with y hv hi'
  exact regularWithin_of_invertible hv hi'

lemma RegularWithin.smoothSectionWithin_inverse [CompleteSpace E]
    (h : θ.RegularWithin P n s x) :
    (P.hom (tangentBundle X)).SmoothSectionWithin n (fun y => (θ y).inverse) s x :=
  h.smoothSectionWithin.clm_inverse h.isInvertible

lemma RegularWithin.pullWithin [RegularModel X ⊤] [RegularModel Y ⊤]
    [CompleteSpace E]
    {Q : VectorBundle Y V} {θ : Solder Y V} (h : θ.RegularWithin Q n t (f x))
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin (n+1) f s x) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    (hi : (diffWithin f s x).IsInvertible) :
    (θ.pullWithin f s).RegularWithin (Q.pull f) n s x := by
  have hv := Bundle.SmoothSectionWithin.pull' (p := f) h.smoothSectionWithin (hf.of_le (le_self_add)) hm
  rw [← Bundle.hom_pull] at hv
  exact regularWithin_of_invertible (hv.clm_comp (hf.smoothSectionWithin_diffWithin le_rfl hx hs))
    (h.isInvertible.comp hi)

lemma RegularAt.pull [RegularModel X ⊤] [RegularModel Y ⊤]
    [CompleteSpace E]
    {Q : VectorBundle Y V} {θ : Solder Y V} (h : θ.RegularAt Q n (f x))
    (hf : SmoothAt (n+1) f x) (hi : (diff f x).IsInvertible) :
    (θ.pull f).RegularAt (Q.pull f) n x :=
  RegularWithin.pullWithin h (mem_univ _) uniqueDiffOnLeaves_univ hf (.of_forall fun _ => mem_univ _) hi

end Vector

variable [InnerProductSpace ℝ V]

lemma metric_apply (θ : Solder X V) (x : X) (u v : E) :
    θ.metric x u v = Gram.std V (θ x u) (θ x v) := rfl

lemma metric_pullWithin (f : X → Y) (s : Set X) (θ : Solder Y V) :
    (θ.pullWithin f s).metric = θ.metric.pullWithin f s := by
  funext x; ext; rfl

lemma RegularWithin.iso {P : VectorBundle X V} {θ : Solder X V} (h : θ.RegularWithin P n s x) :
    IsGramIso (θ.metric x) (Gram.std V) (θ x) :=
  ⟨h.isInvertible, fun _ _ => rfl⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [OrthogonalAction G V]
  {P Q : Bundle X G} {θ : Solder X V} {k : X → G}

lemma rotate_apply (k : X → G) (θ : Solder X V) (x : X) (v : E) :
    θ.rotate k x v = OrthogonalAction.rot G V (k x) (θ x v) := rfl

lemma metric_rotate (k : X → G) (θ : Solder X V) :
    (θ.rotate k).metric = θ.metric := by
  funext y
  ext u v
  exact OrthogonalAction.iso (k y) (θ y u) (θ y v)

lemma RegularWithin.metric [FiniteDimensional ℝ E]
    (h : P.SmoothSolderWithin n θ s x) : θ.metric.SmoothMetricWithin n s x :=
  (OrthogonalAction.smoothFiberMetric P V).smoothFiberMetricWithin.pull h.smoothSectionWithin h.isInvertible.injective

lemma RegularWithin.rotate
    (h : P.SmoothSolderWithin n θ s x) (hk : P.SmoothBundleMapWithin Q n k s x) :
    Q.SmoothSolderWithin n (θ.rotate k) s x := by
  refine ⟨(hk.push _).smoothSectionWithin.clm_comp h.smoothSectionWithin, h.2.mono ?_⟩
  intro y hy
  exact ContinuousLinearMap.isInvertible_equiv_comp.mpr hy

lemma RegularWithin.metric_one [FiniteDimensional ℝ E]
    {θ : Solder X V} (h : θ.RegularWithin 1 n s x) :
    θ.metric.SmoothMetricWithin n s x :=
  (Bundle.smoothFiberMetricWithin_const (.std V)).pull h.smoothSectionWithin h.isInvertible.injective

lemma Regular.metric [FiniteDimensional ℝ E]
    (h : P.SmoothSolder n θ) : θ.metric.SmoothMetric n :=
  fun x => RegularWithin.metric (h x)

lemma Regular.metric_one [FiniteDimensional ℝ E]
    (h : θ.Regular 1 n) : θ.metric.SmoothMetric n :=
  fun x => RegularWithin.metric_one (h x)

lemma smoothSolderWithin_one :
    (1 : Bundle X G).SmoothSolderWithin n θ s x ↔ θ.RegularWithin 1 n s x := by
  rw [Bundle.SmoothSolderWithin, Bundle.push_one]

lemma smoothSolderAt_one : (1 : Bundle X G).SmoothSolderAt n θ x ↔ θ.RegularAt 1 n x :=
  smoothSolderWithin_one

lemma smoothSolderOn_one : (1 : Bundle X G).SmoothSolderOn n θ s ↔ θ.RegularOn 1 n s := by
  rw [Bundle.SmoothSolderOn, Bundle.push_one]

lemma smoothSolder_one : (1 : Bundle X G).SmoothSolder n θ ↔ θ.Regular 1 n := by
  rw [Bundle.SmoothSolder, Bundle.push_one]

lemma RegularWithin.rotate_frame_inv (h : P.SmoothSolderWithin n θ s x) :
    (θ.rotate (fun y => (P.frame x y)⁻¹)).RegularWithin 1 n s x := by
  have hk : P.SmoothBundleMapWithin 1 n (fun y => (P.frame x y)⁻¹) s x := by
    simpa [Bundle.SmoothBundleMapWithin] using
      (smoothWithin_const : SmoothWithin n (fun _ => (1 : G)) s x)
  exact smoothSolderWithin_one.mp (h.rotate hk)

lemma RegularWithin.rotate_one
    (h : θ.RegularWithin 1 n s x) (hk : SmoothWithin n k s x) :
    (θ.rotate k).RegularWithin 1 n s x := by
  have h1 : (1 : Bundle X G).SmoothSolderWithin n θ s x := smoothSolderWithin_one.mpr h
  exact smoothSolderWithin_one.mp (h1.rotate (Bundle.smoothFrameWithin_one.mpr hk).smoothBundleMapWithin)

lemma RegularAt.rotate_one
    (h : θ.RegularAt 1 n x) (hk : SmoothAt n k x) :
    (θ.rotate k).RegularAt 1 n x := RegularWithin.rotate_one h hk

end Solder

lemma Solder.RegularWithin.solder_pullWithin [RegularModel X ⊤] [RegularModel Y ⊤]
    [CompleteSpace E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : Type*} [Group G] [TopologicalSpace G] [Space G] [OrthogonalAction G V]
    {P : Bundle Y G} {θ : Solder Y V}
    (h : P.SmoothSolderWithin n θ t (f x))
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin (n+1) f s x) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    (hi : (diffWithin f s x).IsInvertible) :
    (P.pull f).SmoothSolderWithin n (θ.pullWithin f s) s x :=
  h.pullWithin hx hs hf hm hi

namespace Bundle

variable [RegularModel X ⊤] [RegularModel Y ⊤]
  {g : Riemannian X} {h : Riemannian Y}

lemma SmoothFiberMetricWithin.pullWithin [FiniteDimensional ℝ E] (hh : h.SmoothMetricWithin n t (f x))
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin (n+1) f s x) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    (hi : Function.Injective (diffWithin f s x)) :
    (h.pullWithin f s).SmoothMetricWithin n s x :=
  (hh.comp' (hf.of_le le_self_add) hm).pull (hf.smoothSectionWithin_diffWithin le_rfl hx hs) hi

lemma SmoothFiberMetricAt.pullRiem [FiniteDimensional ℝ E] (hh : h.SmoothMetricAt n (f x))
    (hf : SmoothAt (n+1) f x) (hi : Function.Injective (diff f x)) :
    (h.pull f).SmoothMetricAt n x :=
  SmoothFiberMetricWithin.pullWithin hh (mem_univ _) uniqueDiffOnLeaves_univ hf (.of_forall fun _ => mem_univ _) hi

lemma SmoothFiberMetricWithin.crossRiem {y : Y} (hg : g.SmoothMetricWithin n s x)
    (hh : h.SmoothMetricWithin n t y) :
    (g.cross h).SmoothMetricWithin n (s ×ˢ t) (x,y) := by
  have g₁ := SmoothFiberMetricWithin.comp (f := Prod.fst) (u := s ×ˢ t) (y := (x,y)) hg smoothWithin_fst (fun _ h => h.1)
  have g₂ := SmoothFiberMetricWithin.comp (f := Prod.snd) (u := s ×ˢ t) (y := (x,y)) hh smoothWithin_snd (fun _ h => h.2)
  refine ⟨?_, (g₁.2.and g₂.2).mono (fun _ h => h.1.cross h.2)⟩
  have π₁ := (smoothWithin_fst : SmoothWithin (n+1) _ _ _).smoothSectionWithin_diffWithin le_rfl (mem_univ (x,y)) uniqueDiffOnLeaves_univ
  have π₂ := (smoothWithin_snd : SmoothWithin (n+1) _ _ _).smoothSectionWithin_diffWithin le_rfl (mem_univ (x,y)) uniqueDiffOnLeaves_univ
  rw [show diffWithin Prod.fst univ = _ from funext (diff_prod1 (X := X) (Y := Y))] at π₁
  rw [show diffWithin Prod.snd univ = _ from funext (diff_prod2 (X := X) (Y := Y))] at π₂
  exact (g₁.smoothSectionWithin.gram_pull (π₁.mono (subset_univ _))).add (g₂.smoothSectionWithin.gram_pull (π₂.mono (subset_univ _)))

lemma SmoothFiberMetricAt.crossRiem {y : Y} (hg : g.SmoothMetricAt n x) (hh : h.SmoothMetricAt n y) :
    (g.cross h).SmoothMetricAt n (x,y) := by
  have hg' : g.SmoothMetricWithin n univ x := hg
  have hh' : h.SmoothMetricWithin n univ y := hh
  have h := hg'.crossRiem hh'
  rw [univ_prod_univ] at h
  exact h

end Bundle

end Yamabe.Manifolds

end

end

end OAI
