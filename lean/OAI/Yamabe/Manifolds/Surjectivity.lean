module

public import OAI.Yamabe.Manifolds.Bundle.VectorBundle
public import OAI.Yamabe.Manifolds.Model
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
import OAI.Yamabe.Continuation.OpenSurjectivity
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace OAI

/-!
# Surjective and bijective fiber maps are open conditions
-/

public section
open Set Filter Topology Function

namespace Yamabe.Manifolds.Bundle

variable {X E F : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : VectorBundle X E} {Q : VectorBundle X F}
  {n : ℕ∞} {A : X → E →L[ℝ] F} {s : Set X} {x : X}

/-- Eventual membership for open sets invariant under change of frames. -/
theorem SmoothSectionWithin.eventually_of_invariant (h : (P.hom Q).SmoothSectionWithin n A s x)
    (U : Set (E →L[ℝ] F)) (hU : IsOpen U)
    (hi : ∀ (e : E ≃L[ℝ] E) (f : F ≃L[ℝ] F) {a}, a ∈ U → e.arrowCongr f a ∈ U)
    (hx : A x ∈ U) :
    ∀ᶠ y in 𝓝[s] x, A y ∈ U := by
  let g y := ((P.hom Q).frame x y).symm (A y)
  have hg : SmoothWithin n g s x := h
  have h0 : g x ∈ U := hi (P.frame x x).symm (Q.frame x x).symm hx
  filter_upwards [hg.continuousWithinAt (hU.mem_nhds h0)] with y hy
  rw [← ((P.hom Q).frame x y).apply_symm_apply (A y)]
  exact hi (P.frame x y) (Q.frame x y) hy

variable [CompleteSpace E] [CompleteSpace F]

private theorem isOpen_bijective :
    IsOpen {a : E →L[ℝ] F | Bijective a} := by
  have : {a : E →L[ℝ] F | Bijective a} =
      Set.range (fun e : E ≃L[ℝ] F => (e : E →L[ℝ] F)) := by
    ext a
    constructor
    · intro (ha : Bijective a)
      exact ⟨.ofBijective a (LinearMap.ker_eq_bot.mpr ha.1)
        (LinearMap.range_eq_top.mpr ha.2), ContinuousLinearEquiv.coe_ofBijective ..⟩
    · rintro ⟨e, rfl⟩
      exact e.bijective
  rw [this]
  exact ContinuousLinearEquiv.isOpen

theorem SmoothSectionWithin.eventually_surjective (h : (P.hom Q).SmoothSectionWithin n A s x)
    (ha : Surjective (A x)) :
    ∀ᶠ y in 𝓝[s] x, Surjective (A y) := by
  refine h.eventually_of_invariant {a | Surjective a} Continuation.isOpen_surjective ?_ ha
  intro e f a (h : Surjective a)
  exact f.surjective.comp (h.comp e.symm.surjective)

theorem SmoothSectionAt.eventually_surjective (h : (P.hom Q).SmoothSectionAt n A x)
    (ha : Surjective (A x)) :
    ∀ᶠ y in 𝓝 x, Surjective (A y) := by
  rw [← nhdsWithin_univ]
  exact SmoothSectionWithin.eventually_surjective h ha

theorem SmoothSectionWithin.eventually_bijective (h : (P.hom Q).SmoothSectionWithin n A s x)
    (ha : Bijective (A x)) :
    ∀ᶠ y in 𝓝[s] x, Bijective (A y) := by
  refine h.eventually_of_invariant {a | Bijective a} isOpen_bijective ?_ ha
  intro e f a (h : Bijective a)
  exact f.bijective.comp (h.comp e.symm.bijective)

theorem SmoothSectionAt.eventually_bijective (h : (P.hom Q).SmoothSectionAt n A x)
    (ha : Bijective (A x)) :
    ∀ᶠ y in 𝓝 x, Bijective (A y) := by
  rw [← nhdsWithin_univ]
  exact SmoothSectionWithin.eventually_bijective h ha

end Yamabe.Manifolds.Bundle

namespace Yamabe.Manifolds

variable {X E Y F : Type*}
  [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [RegularModel X 1]
  [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [RegularModel Y 1]
  {f : X → Y} {s : Set X} {x : X}

theorem SmoothWithin.eventually_surjective (h : SmoothWithin 1 f s x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (hd : Surjective (diffWithin f s x)) :
    ∀ᶠ y in 𝓝[s] x, Surjective (diffWithin f s y) :=
  (h.smoothSectionWithin_diffWithin (by simp : 0 + 1 ≤ (1 : ℕ∞)) hx hs).eventually_surjective hd

theorem SmoothAt.eventually_surjective (h : SmoothAt 1 f x)
    (hd : Surjective (diff f x)) :
    ∀ᶠ y in 𝓝 x, Surjective (diff f y) := by
  rw [← nhdsWithin_univ]
  exact SmoothWithin.eventually_surjective h (mem_univ _) uniqueDiffOnLeaves_univ hd

theorem SmoothWithin.eventually_bijective (h : SmoothWithin 1 f s x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (hd : Bijective (diffWithin f s x)) :
    ∀ᶠ y in 𝓝[s] x, Bijective (diffWithin f s y) :=
  (h.smoothSectionWithin_diffWithin (by simp : 0 + 1 ≤ (1 : ℕ∞)) hx hs).eventually_bijective hd

theorem SmoothAt.eventually_bijective (h : SmoothAt 1 f x)
    (hd : Bijective (diff f x)) :
    ∀ᶠ y in 𝓝 x, Bijective (diff f y) := by
  rw [← nhdsWithin_univ]
  exact SmoothWithin.eventually_bijective h (mem_univ _) uniqueDiffOnLeaves_univ hd

end Yamabe.Manifolds

end

end OAI
