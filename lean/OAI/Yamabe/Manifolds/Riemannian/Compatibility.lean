module

public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Lie.Exponential

namespace OAI

/-!
# Metric compatibility of vector bundle connections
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
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {x : X} {s : Set X}

lemma VectorConnection.gram_apply (A : VectorConnection X V) (x : X) (z : E) (h : Gram V) (u v : V) :
    A.gram x z h u v = -(h (A x z u) v + h u (A x z v)) := by
  change (0 : ℝ) - h u (A x z v) - h (A x z u) v = _
  abel

lemma VectorConnection.gram_zero : (0 : VectorConnection X V).gram = 0 := by
  funext y
  ext z g u v
  rw [VectorConnection.gram_apply]
  simp

/-- A three-tensor symmetric in its first two and antisymmetric in its last two
indices must vanish. -/
lemma Riemannian.symm_skew {I : Type*} (b : I → I → I → ℝ)
    (h : ∀ i j k, b i j k = b j i k)
    (g : ∀ i j k, b i j k + b i k j = 0)
    (i j k : I) : b i j k = 0 := by
  linarith [h i j k, h j k i, h k i j, g i j k, g j k i, g k i j]

namespace Bundle

lemma covariantDerivativeWithin_gram (P : VectorBundle X V) (A : VectorConnection X V)
    (g : X → Gram V) (s : Set X) (x : X)
    (z : E) (u v : V) :
    P.gram.covariantDerivativeWithin A.gram g s x z u v =
      P.gram.covariantDerivativeWithin 0 g s x z u v - (g x (A x z u) v + g x u (A x z v)) := by
  nth_rw 1 [← zero_add A.gram]
  rw [covariantDerivativeWithin_add_conn, add_apply, add_apply, add_apply, ContinuousLinearMap.flip_apply,
    VectorConnection.gram_apply, sub_eq_add_neg]

private lemma exists_section_with_value (P : VectorBundle X V) (s : Set X) (x : X) (v : V) :
    ∃ a, P.SmoothSectionWithin 1 a s x ∧ a x = v :=
  ⟨fun y => P.frame x y ((P.frame x x).symm v),
    smoothFrameWithin_frame.cle_apply smoothWithin_const, (P.frame x x).apply_symm_apply _⟩

variable [RegularModel X 1]
  {P : VectorBundle X V} {Q : VectorBundle X W}
  {g : X → Gram V} {h : X → Gram W}

lemma diffWithin_pairing {v w : X → V}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1)
    (hg : P.gram.SmoothSectionWithin 1 g s x) (hv : P.SmoothSectionWithin 1 v s x) (hw : P.SmoothSectionWithin 1 w s x)
    (A : VectorConnection X V) (z : E) :
    diffWithin (fun y => g y (v y) (w y)) s x z =
      P.gram.covariantDerivativeWithin A.gram g s x z (v x) (w x) +
      g x (P.covariantDerivativeWithin A v s x z) (w x) + g x (v x) (P.covariantDerivativeWithin A w s x z) := by
  have hd : P.dual.frame x x = 1 := by
    rw [frame_hom, hP]
    ext; rfl
  have h1 := covariantDerivativeWithin_apply hx hs hP (Q := 1) rfl (hg.clm_apply hv) hw A 0 z
  have h2 := covariantDerivativeWithin_apply hx hs hP hd hg hv A (A.hom 0) z
  rw [one_covariantDerivativeWithin_zero_conn, h2, add_apply] at h1
  exact h1

lemma covariantDerivativeWithin_gram_pull {a : X → V →L[ℝ] W}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    (hh : Q.gram.SmoothSectionWithin 1 h s x) (ha : (P.hom Q).SmoothSectionWithin 1 a s x)
    (A : VectorConnection X V) (B : VectorConnection X W) (z : E) (u v : V) :
    P.gram.covariantDerivativeWithin A.gram (fun y => (h y).pull (a y)) s x z u v =
      Q.gram.covariantDerivativeWithin B.gram h s x z (a x u) (a x v) +
      h x ((P.hom Q).covariantDerivativeWithin (A.hom B) a s x z u) (a x v) +
      h x (a x u) ((P.hom Q).covariantDerivativeWithin (A.hom B) a s x z v) := by
  obtain ⟨U, hU, rfl⟩ := exists_section_with_value P s x u
  obtain ⟨V, hV, rfl⟩ := exists_section_with_value P s x v
  have h1 := diffWithin_pairing hx hs hP (hh.gram_pull ha) hU hV A z
  have h2 := diffWithin_pairing hx hs hQ hh (ha.clm_apply hU) (ha.clm_apply hV) B z
  rw [covariantDerivativeWithin_apply hx hs hP hQ ha hU A B z, covariantDerivativeWithin_apply hx hs hP hQ ha hV A B z,
    map_add, add_apply, map_add] at h2
  have aux {p q r s t u : ℝ} (e : p + q + r = s + (t + q) + (u + r)) : p = s + t + u := by
    linarith
  exact aux (h1.symm.trans h2)

lemma covariantDerivativeWithin_gram_symm
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1)
    (hg : P.SmoothFiberMetricWithin 1 g s x)
    (A : VectorConnection X V) (z : E) (u v : V) :
    P.gram.covariantDerivativeWithin A.gram g s x z u v = P.gram.covariantDerivativeWithin A.gram g s x z v u := by
  obtain ⟨U, hU, rfl⟩ := exists_section_with_value P s x u
  obtain ⟨V, hV, rfl⟩ := exists_section_with_value P s x v
  have e := diffWithin_congr hx (f := fun y => g y (U y) (V y))
    (g := fun y => g y (V y) (U y))
    (hg.eventually_isGram.mono fun _ h => h.symm _ _)
  have h := diffWithin_pairing hx hs hP hg.smoothSectionWithin hU hV A z
  rw [e, diffWithin_pairing hx hs hP hg.smoothSectionWithin hV hU A z,
    hg.isGram.symm _ (U x), hg.isGram.symm (V x)] at h
  rw [add_right_comm] at h
  exact (add_right_cancel (add_right_cancel h)).symm

lemma parallel_of_symm {P : VectorBundle X E} {A : VectorConnection X E} {B : VectorConnection X W}
    {a : X → E →L[ℝ] W}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    (hh : Q.SmoothFiberMetricWithin 1 h s x) (ha : (P.hom Q).SmoothSectionWithin 1 a s x)
    (hi : (a x).IsInvertible)
    (hA : P.gram.covariantDerivativeWithin A.gram (fun y => (h y).pull (a y)) s x = 0)
    (hB : Q.gram.covariantDerivativeWithin B.gram h s x = 0)
    (hsymm : ∀ u v, (P.hom Q).covariantDerivativeWithin (A.hom B) a s x u v =
                       (P.hom Q).covariantDerivativeWithin (A.hom B) a s x v u) :
    (P.hom Q).covariantDerivativeWithin (A.hom B) a s x = 0 := by
  let d := (P.hom Q).covariantDerivativeWithin (A.hom B) a s x
  change d = 0
  ext u v
  apply hh.isGram.ext_left
  intro w
  obtain ⟨w,rfl⟩ := hi.surjective w
  simp only [zero_apply, map_zero]
  refine Riemannian.symm_skew (fun i j k => h x (d i j) (a x k)) ?_ ?_ u v w
  · intro i j k
    rw [show d i j = _ from hsymm i j]
  intro i j k
  have e := covariantDerivativeWithin_gram_pull hx hs hP hQ hh.smoothSectionWithin ha A B i j k
  rw [hA, hB, hh.isGram.symm (a x j)] at e
  simpa only [zero_apply, zero_add] using e.symm

lemma gram_parallel_pullWithin
    {Y : Type*} [TopologicalSpace Y] [Space Y]
    {F : Type*} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [RegularModel Y 1] {f : Y → X} {y : Y} {t : Set Y}
    {A : VectorConnection X V}
    (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f t y) (hm : ∀ᶠ z in 𝓝[t] y, f z ∈ s)
    (hg : P.gram.SmoothSectionWithin 1 g s (f y))
    (hmtr : P.gram.covariantDerivativeWithin A.gram g s (f y) = 0) :
    (P.pull f).gram.covariantDerivativeWithin (VectorConnection.gram (Connection.pullWithin f t A)) (g ∘ f) t y = 0 := by
  have h := covariantDerivativeWithin_pullWithin' (A := A.gram) hy ht hs hf hm hg
  rw [Connection.pullWithin, hmtr, ContinuousLinearMap.zero_comp] at h
  exact h

omit [RegularModel X 1] in
lemma covariantDerivativeWithin_gram_equiv
    {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [CompleteSpace V]
    (P : Bundle X G) (A : Connection X G) (ρ : G →G (V ≃L[ℝ] V))
    (s : Set X) (g : Gram V) (hρ : ∀ a u v, g (ρ a u) (ρ a v) = g u v) :
    (P.push ρ).gram.covariantDerivativeWithin (VectorConnection.gram (Connection.push ρ A)) (fun _ => g) s = 0 := by
  have h := covariantDerivativeWithin_equiv₂ P A ρ ρ 1 s g hρ
  have h0 : Connection.push (1 : G →G (ℝ ≃L[ℝ] ℝ)) A = 0 := by
    funext y
    rw [Connection.push, SmoothGroupHom.dLie_one, ContinuousLinearMap.zero_comp]
    rfl
  rw [h0] at h
  exact h

lemma SmoothConnectionWithin.gram [CompleteSpace V] {n : ℕ∞} {A : VectorConnection X V}
    (hA : P.SmoothConnectionWithin n A s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    P.gram.SmoothConnectionWithin n A.gram s x := by
  have h0 : (1 : VectorBundle X ℝ).SmoothConnectionWithin n 0 s x :=
    smoothConnectionWithin_one_iff.mpr smoothSectionWithin_zero
  exact hA.hom (hA.hom h0 hx hs hP regularWithin_one) hx hs hP (hP.hom regularWithin_one)

end Bundle

end Yamabe.Manifolds

end

end

end OAI
