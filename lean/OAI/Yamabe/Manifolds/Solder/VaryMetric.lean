module

public import OAI.Yamabe.Manifolds.Bundle.Bundle
public import OAI.Yamabe.Manifolds.Riemannian.Families
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

namespace OAI

/-! Vary the metric of a solder field by positive transport. -/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds.Solder

open Filter Set Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {x : X}

section
variable (θ : Solder X V) {g : Riemannian X} (hθ : (θ x).IsInvertible)
include hθ
omit [FiniteDimensional ℝ E] in
private lemma isGram_metric_aux : IsGram (θ.metric x) := (IsGram.std _).pull hθ.injective

lemma iso_vary (hg : IsGram (g x)) :
    IsGramIso (g x) (Gram.std V) (θ.vary g x) :=
  (IsGramIso.of_pull _ hθ).comp (hg.transport (isGram_metric_aux θ hθ))

lemma metric_vary (hg : IsGram (g x)) : (θ.vary g).metric x = g x :=
  (θ.iso_vary hθ hg).pull_eq

lemma vary_metric : θ.vary θ.metric x = θ x := by
  rw [vary, (isGram_metric_aux θ hθ).transport_self, ContinuousLinearMap.comp_id]

open ContinuousLinearMap in
lemma mix_vary_inverse_isInvertible (hg : IsGram (g x)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ((1 - t) • (θ x).inverse + t • (θ.vary g x).inverse).IsInvertible := by
  have h := isGram_metric_aux θ hθ
  have hi := (h.transport_mix_invertible hg ht).comp hθ.inverse
  rw [add_comp, smul_comp, smul_comp, id_comp] at hi
  rw [vary, hθ.inverse_comp_of_left, hg.transport_inverse h]
  exact hi

omit hθ in
lemma pullWithin_vary {Y : Type*} [TopologicalSpace Y] [Space Y]
    {F : Type*} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : Y → X} {s : Set Y} {y : Y}
    (hi : (diffWithin f s y).IsInvertible)
    (hθ : (θ (f y)).IsInvertible) (hg : IsGram (g (f y))) :
    (θ.vary g).pullWithin f s y = ((θ.pullWithin f s).vary (g.pullWithin f s)) y := by
  have hg' := hg.pull hi.injective
  have h' := (isGram_metric_aux θ hθ).pull hi.injective
  ext v
  exact congrArg (θ (f y)) ((IsGramIso.of_pull _ hi).transport_natural
    (IsGramIso.of_pull _ hi) hg' h' v)

end

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G]

omit [FiniteDimensional ℝ E] in
lemma rotate_vary [OrthogonalAction G V] (k : X → G) (θ : Solder X V) (g : Riemannian X) :
    (θ.vary g).rotate k = (θ.rotate k).vary g := by
  have he : (θ.rotate k).metric = θ.metric := by
    funext y
    ext a b
    exact OrthogonalAction.iso (k y) _ _
  funext y
  unfold vary
  rw [he]
  rfl

variable {n : ℕ∞}

section
variable {Z W : Type*} [TopologicalSpace Z] [Space Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {D : VectorBundle Z W} {Q : VectorBundle Z V}
  {s : Set Z} {z : Z}

private lemma comp_aux {A : Z → W →L[ℝ] V} {B : Z → W →L[ℝ] W}
    (ha : (D.hom Q).SmoothSectionWithin n A s z) (hb : (D.hom D).SmoothSectionWithin n B s z) :
    (D.hom Q).SmoothSectionWithin n (fun y ↦ A y ∘L B y) s z := by
  refine (SmoothWithin.clm_comp ha hb).congr_of_insert (fun y _ ↦ ?_)
  ext v
  change (Q.frame z y).symm (A y (B y (D.frame z y v))) =
    (Q.frame z y).symm (A y (D.frame z y ((D.frame z y).symm (B y (D.frame z y v)))))
  rw [ContinuousLinearEquiv.apply_symm_apply]

private lemma vary_aux [FiniteDimensional ℝ W] {A : Z → W →L[ℝ] V} {g : Z → Gram W}
    (ha : (D.hom Q).SmoothSectionWithin n A s z ∧ ∀ᶠ y in 𝓝[insert z s] z, (A y).IsInvertible)
    (hg : D.SmoothFiberMetricWithin n g s z) (hs : Q.SmoothFiberMetricWithin n (fun _ ↦ Gram.std V) s z) :
    let B := fun y ↦ A y ∘L (g y).transport ((Gram.std V).pull (A y))
    (D.hom Q).SmoothSectionWithin n B s z ∧ ∀ᶠ y in 𝓝[insert z s] z, (B y).IsInvertible := by
  have hz : (A z).IsInvertible := ha.2.self_of_nhdsWithin (mem_insert _ _)
  have hh := hs.pull ha.1 hz.injective
  refine ⟨comp_aux ha.1 (hg.transport hh), ?_⟩
  filter_upwards [ha.2, hg.2, hh.2] with y hi hg hh
  exact hi.comp (hg.transport hh).isInvertible

end

variable {s : Set X} {P : Bundle X G}

section
variable {θ : Solder X V} {g : Riemannian X}

lemma RegularWithin.vary [OrthogonalAction G V] (hθ : P.SmoothSolderWithin n θ s x)
    (hg : g.SmoothMetricWithin n s x) :
    P.SmoothSolderWithin n (θ.vary g) s x :=
  vary_aux hθ hg (Bundle.smoothFiberMetricWithin_of_invariant (.std V) (.of_forall fun _ ↦ OrthogonalAction.iso _))

lemma RegularWithin.vary_one (hθ : θ.RegularWithin 1 n s x) (hg : g.SmoothMetricWithin n s x) :
    (θ.vary g).RegularWithin 1 n s x :=
  vary_aux hθ hg (Bundle.smoothFiberMetricWithin_const (.std V))

end

variable {T : Type*} [TopologicalSpace T] [Space T]
  {θ : T → Solder X V} {g : T → Riemannian X} {p : T}

lemma RegularFamilyWithin.vary [OrthogonalAction G V] (hθ : P.SolderFamilyWithin n θ s p x)
    (hg : Riemannian.MetricFamilyWithin n g s p x) :
    P.SolderFamilyWithin n (fun t ↦ (θ t).vary (g t)) s p x :=
  vary_aux (D := (tangentBundle X).pull (Prod.snd : T × X → X))
    (g := fun z ↦ g z.1 z.2) (A := fun z ↦ θ z.1 z.2) (Q := (P.push (OrthogonalAction.rot G V)).pull Prod.snd) hθ hg
    (Bundle.smoothFiberMetricWithin_of_invariant (.std V) (.of_forall fun _ ↦ OrthogonalAction.iso _))

lemma RegularFamilyWithin.vary_one (hθ : RegularFamilyWithin 1 n θ s p x)
    (hg : Riemannian.MetricFamilyWithin n g s p x) :
    RegularFamilyWithin 1 n (fun t ↦ (θ t).vary (g t)) s p x :=
  vary_aux (D := (tangentBundle X).pull (Prod.snd : T × X → X))
    (g := fun z ↦ g z.1 z.2) (A := fun z ↦ θ z.1 z.2) (Q := 1) hθ hg (Bundle.smoothFiberMetricWithin_const (.std V))

end Yamabe.Manifolds.Solder

end

end

end OAI
