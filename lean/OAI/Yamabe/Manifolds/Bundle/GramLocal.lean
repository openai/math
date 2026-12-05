module

public import OAI.Yamabe.Manifolds.Bundle.Bundle
public import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-! Local bundle metric lemmas: locality assuming a good bundle; local isometries. -/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds.Bundle

open Set Filter Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X E F : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : VectorBundle X E} {Q : VectorBundle X F} {n : ℕ∞} {g : X → Gram E} {h : X → Gram F}
  {s : Set X} {x : X}

lemma RegularWithin.gram (hp : P.RegularWithin n s x) : P.gram.RegularWithin n s x :=
  hp.hom (hp.hom regularWithin_one)

lemma RegularAt.gram (hp : P.RegularAt n x) : P.gram.RegularAt n x :=
  hp.hom (hp.hom regularAt_one)

lemma RegularOn.gram (hp : P.RegularOn n s) : P.gram.RegularOn n s :=
  hp.hom (hp.hom regularOn_one)

lemma Regular.gram (hp : P.Regular n) : P.gram.Regular n :=
  hp.hom (hp.hom regular_one)

lemma SmoothFiberMetricWithin.eventually_insert (hg : P.SmoothFiberMetricWithin n g s x)
    (hp : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[insert x s] x, P.SmoothFiberMetricWithin n g (insert x s) y := by
  filter_upwards [hg.smoothSectionWithin.eventually_insert hp.gram, eventually_mem_nhdsWithin,
    eventually_eventually_nhdsWithin.2 hg.2] with y hv hy hi
  exact ⟨hv, by rw [insert_eq_of_mem hy]; exact hi⟩

lemma SmoothFiberMetricWithin.eventually (hg : P.SmoothFiberMetricWithin n g s x)
    (hp : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[s] x, P.SmoothFiberMetricWithin n g s y :=
  ((hg.eventually_insert hp).filter_mono
    (nhdsWithin_mono _ (subset_insert _ _))).mono fun _ hy ↦ hy.mono (subset_insert _ _)

lemma SmoothFiberMetricAt.eventually (hg : P.SmoothFiberMetricAt n g x) (hp : P.RegularAt n x) :
    ∀ᶠ y in 𝓝 x, P.SmoothFiberMetricAt n g y := by
  simpa only [nhdsWithin_univ, SmoothFiberMetricAt] using SmoothFiberMetricWithin.eventually hg hp

lemma smoothFiberMetricWithin_frame_apply (P : VectorBundle X E) {g : Gram E} (hg : IsGram g) :
    P.SmoothFiberMetricWithin n (fun y ↦ P.gram.frame x y g) s x := by
  refine ⟨smoothSectionWithin_frame_apply smoothWithin_const, .of_forall fun y ↦ ?_⟩
  refine (P.isGramIso_frame x y _).isGram_iff.mp ?_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact hg

/-- Extend a linear isometry to a local bundle isometry. -/
lemma SmoothFiberMetricWithin.exists_local_iso [FiniteDimensional ℝ E]
    (hg : P.SmoothFiberMetricWithin n g s x) (hh : Q.SmoothFiberMetricWithin n h s x)
    {A : E →L[ℝ] F} (ha : IsGramIso (g x) (h x) A) :
    ∃ B, (P.hom Q).SmoothSectionWithin n B s x ∧ B x = A ∧
      ∀ᶠ y in 𝓝[insert x s] x, IsGramIso (g y) (h y) (B y) := by
  let B (y) := (P.hom Q).frame x y (((P.hom Q).frame x x).symm A)
  have hb : (P.hom Q).SmoothSectionWithin n B s x := smoothSectionWithin_frame_apply smoothWithin_const
  have he : B x = A := ContinuousLinearEquiv.apply_symm_apply ..
  have hi (y) : (B y).IsInvertible := by
    apply (isInvertible_frame_hom_symm (P := P) (Q := Q) (x := x) (y := y)).mp
    simp only [B, ContinuousLinearEquiv.symm_apply_apply, isInvertible_frame_hom_symm]
    exact ha.isInvertible
  have hk := hh.pull hb (hi x).injective
  refine ⟨_, hb.clm_comp (hg.transport hk), ?_, ?_⟩
  · rw [he, ha.pull_eq, hg.isGram.transport_self]
    rfl
  · filter_upwards [hg.2, hk.2] with y hg hk
    exact (IsGramIso.of_pull _ (hi y)).comp (hg.transport hk)

end Yamabe.Manifolds.Bundle

end

end

end OAI
