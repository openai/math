module

public import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
# Further vector bundle lemmas
-/

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {X : Type*} [TopologicalSpace X] [Space X]
variable {n : ℕ∞} {s : Set X} {x : X}

namespace Bundle

variable {P : VectorBundle X E} {Q : VectorBundle X F} {f : X → E}

theorem smoothSectionWithin_of_eventually_forall_nat (hx : x ∈ s) (hP : P.RegularWithin n s x)
    (h : ∀ᶠ y in 𝓝[s] x, ∀ k : ℕ, (k:ℕ∞) ≤ n → P.SmoothSectionWithin k f s y) :
    P.SmoothSectionWithin n f s x := by
  constructor
  rw [insert_eq_of_mem hx]
  filter_upwards [h, hP.eventually_frame] with _ hy he
  exact fits_iff_forall_nat.mpr fun k hk => ((hy k hk).coord (he.of_le hk)).fits

theorem smoothSectionAt_of_eventually_forall_nat (hP : P.RegularAt n x)
    (h : ∀ᶠ y in 𝓝 x, ∀ k : ℕ, (k:ℕ∞) ≤ n → P.SmoothSectionAt k f y) :
    P.SmoothSectionAt n f x :=
  smoothSectionWithin_of_eventually_forall_nat (mem_univ _) hP (nhdsWithin_le_nhds h)

variable {A : X → E →L[ℝ] F}

@[jet] theorem SmoothSectionWithin.precomp (h : (P.hom Q).SmoothSectionWithin n A s x) (R : VectorBundle X G) :
    ((Q.hom R).hom (P.hom R)).SmoothSectionWithin n
      (fun y => (ContinuousLinearMap.compL ℝ E F G).flip (A y)) s x :=
  (smoothSection_compL P Q R).smoothSectionWithin.clm_flip.clm_apply h

theorem SmoothSectionAt.precomp (h : (P.hom Q).SmoothSectionAt n A x) (R : VectorBundle X G) :
    ((Q.hom R).hom (P.hom R)).SmoothSectionAt n
      (fun y => (ContinuousLinearMap.compL ℝ E F G).flip (A y)) x :=
  SmoothSectionWithin.precomp h R

@[jet] theorem SmoothSectionWithin.postcomp (h : (P.hom Q).SmoothSectionWithin n A s x) (R : VectorBundle X G) :
    ((R.hom P).hom (R.hom Q)).SmoothSectionWithin n
      (fun y => ContinuousLinearMap.compL ℝ G E F (A y)) s x :=
  (smoothSection_compL R P Q).smoothSectionWithin.clm_apply h

theorem SmoothSectionAt.postcomp (h : (P.hom Q).SmoothSectionAt n A x) (R : VectorBundle X G) :
    ((R.hom P).hom (R.hom Q)).SmoothSectionAt n
      (fun y => ContinuousLinearMap.compL ℝ G E F (A y)) x :=
  SmoothSectionWithin.postcomp h R

end Bundle

end Yamabe.Manifolds

end

end

end OAI
