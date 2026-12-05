module

public import OAI.Yamabe.Manifolds.Bundle.TensorConnection

namespace OAI

/-!
# Transport along a vector bundle isomorphism

We compare possibly different fiber models. Preservation of covariant
derivative is conveniently expressed by ∇u = 0 in the Hom bundle.
`transportWithin` is the unique connection on the target satisfying this
condition (`transportWithin_eq_iff`). It coincides with gauge action when
the fiber models agree (`transportWithin_eq_gaugeWithin`). We also compute the
covariant derivative of an inverse Hom section.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Set Filter Topology

namespace Yamabe.Manifolds
variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Bundle

variable {P : VectorBundle X V} {Q : VectorBundle X W} {A : VectorConnection X V} {B : VectorConnection X W}
    {u : X → V ≃L[ℝ] W} {v : X → V} {n : ℕ∞} {s : Set X} {x : X}

/-- Defect of connection preservation, applied to a vector. -/
theorem covariantDerivativeWithin_of_cle (z : E) :
    (P.hom Q).covariantDerivativeWithin (A.hom B) (fun y => (u y).toContinuousLinearMap) s x z =
      (B x - P.transportWithin Q u A s x) z ∘L (u x).toContinuousLinearMap := by
  ext
  simp [transportWithin, covariantDerivativeWithin, VectorConnection.hom_apply]
  abel

theorem transportWithin_eq_iff :
    P.transportWithin Q u A s x = B x ↔
      (P.hom Q).covariantDerivativeWithin (A.hom B) (fun y => (u y).toContinuousLinearMap) s x = 0 := by
  constructor
  · intro h
    ext z
    rw [covariantDerivativeWithin_of_cle, h]
    simp
  · intro h
    ext z w
    have h' := covariantDerivativeWithin_of_cle (P := P) (Q := Q) (u := u) (A := A) (B := B)
      (s := s) (x := x) z
    rw [h] at h'
    symm
    simpa [sub_eq_zero] using DFunLike.congr_fun h'.symm ((u x).symm w)

theorem covariantDerivativeWithin_transportWithin_zero :
    (P.hom Q).covariantDerivativeWithin (A.hom (P.transportWithin Q u A s))
      (fun y => (u y).toContinuousLinearMap) s x = 0 :=
  transportWithin_eq_iff.mp rfl

variable [RegularModel X 1]

theorem covariantDerivativeWithin_transportWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    (hu : (P.hom Q).SmoothSectionWithin 1 (fun y => (u y).toContinuousLinearMap) s x)
    (hv : P.SmoothSectionWithin 1 v s x) :
    Q.covariantDerivativeWithin (P.transportWithin Q u A s) (fun y => u y (v y)) s x =
      (u x).toContinuousLinearMap ∘L P.covariantDerivativeWithin A v s x := by
  ext z
  have h := covariantDerivativeWithin_apply hx hs hP hQ hu hv A (P.transportWithin Q u A s) z
  rw [covariantDerivativeWithin_transportWithin_zero] at h
  simpa using h

variable [CompleteSpace V] [CompleteSpace W]

theorem transportWithin_eq_gaugeWithin {Q : VectorBundle X V} {u : X → V ≃L[ℝ] V}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    (hu : P.SmoothBundleMapWithin Q 1 u s x) :
    P.transportWithin Q u A s x = P.gaugeWithin Q u A s x := by
  apply transportWithin_eq_iff.mpr
  apply ContinuousLinearMap.ext
  intro z
  apply covariantDerivativeWithin_eq_of_apply hx hs hP hQ hu.smoothSectionWithin
  intro v hv
  simp only [zero_apply, zero_add]
  exact DFunLike.congr_fun (covariantDerivativeWithin_gaugeWithin hx hs hP hQ hu hv) z

theorem covariantDerivativeWithin_gaugeWithin_eq_zero {Q : VectorBundle X V} {u : X → V ≃L[ℝ] V}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    (hu : P.SmoothBundleMapWithin Q 1 u s x) :
    (P.hom Q).covariantDerivativeWithin (VectorConnection.hom A (P.gaugeWithin Q u A s))
      (fun y => (u y).toContinuousLinearMap) s x = 0 :=
  transportWithin_eq_iff.mp (transportWithin_eq_gaugeWithin hx hs hP hQ hu)

@[aos, jet]
theorem SmoothConnectionWithin.transportWithin [RegularModel X (n + 1)]
    (hA : P.SmoothConnectionWithin n A s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin (n + 1) s x) (hQ : Q.RegularWithin (n + 1) s x)
    (hu : (P.hom Q).SmoothSectionWithin (n + 1) (fun y => (u y).toContinuousLinearMap) s x) :
    Q.SmoothConnectionWithin n (P.transportWithin Q u A s) s x := by
  obtain ⟨(B : VectorConnection X W), hB⟩ := hQ.exists_smoothConnectionWithin hx hs
  have hD := (hA.hom hB hx hs (hP.of_le le_add_self) (hQ.of_le le_add_self)).covariantDerivativeWithin
    hx hs (hP.hom hQ) hu
  let D := (P.hom Q).covariantDerivativeWithin (A.hom B) (fun y => (u y).toContinuousLinearMap) s
  have he : B - P.transportWithin Q u A s =
      fun y => ((D y).flip ∘L (u y).symm.toContinuousLinearMap).flip := by
    ext y z w
    simp only [Pi.sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, D]
    rw [covariantDerivativeWithin_of_cle]
    simp
  have hi : (Q.hom P).SmoothSectionWithin n (fun y => (u y).symm.toContinuousLinearMap) s x := by
    simpa using (hu.of_le le_self_add).clm_inverse ⟨u x, rfl⟩
  apply hB.of_sub
  rw [ad_gl, ← neg_sub, he]
  exact (hD.clm_flip.clm_comp hi).clm_flip.neg

omit [CompleteSpace W] in
/-- Covariant derivative of an inverse, for sections of a Hom bundle. -/
theorem covariantDerivativeWithin_inverse {f : X → V →L[ℝ] W}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    (hf : (P.hom Q).SmoothSectionWithin 1 f s x) (hi : (f x).IsInvertible)
    (z : E) :
    (Q.hom P).covariantDerivativeWithin (B.hom A) (fun y => (f y).inverse) s x z =
      -((f x).inverse ∘L ((P.hom Q).covariantDerivativeWithin (A.hom B) f s x z) ∘L (f x).inverse) := by
  have hzero : (Q.hom Q).covariantDerivativeWithin (B.hom B) (fun y => f y ∘L (f y).inverse) s x = 0 := by
    rw [← covariantDerivativeWithin_id (P := Q) (A := B) (s := s) (x := x)]
    apply covariantDerivativeWithin_congr hx rfl
    filter_upwards [hf.eventually_isInvertible hi] with y hy
    exact hy.self_comp_inverse
  have h := covariantDerivativeWithin_comp hx hs hQ hP hQ hf (hf.clm_inverse hi) B A B z
  rw [hzero, zero_apply] at h
  ext w
  have e := DFunLike.congr_fun h w
  apply hi.injective
  simpa [hi.self_apply_inverse, eq_neg_iff_add_eq_zero, add_comm] using e.symm

end Bundle
end Yamabe.Manifolds

end

end OAI
