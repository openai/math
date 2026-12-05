module

public import OAI.Yamabe.Manifolds.Bundle.FormCovariantDerivative
public import OAI.Yamabe.Manifolds.Bundle.Connection
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Alternating.Pullback
import OAI.Yamabe.Manifolds.Alternating.Leibniz
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.FDeriv.Equiv

namespace OAI

/-!
# Covariant tensor derivative of a bundle-valued form

* `VectorConnection.alt_apply` and `Bundle.covariantDerivativeWithin_alternatingTensors_apply`: Leibniz rule for evaluation.
* `Bundle.covariantDerivativeWithin_alternatingTensors_contract`: contraction.
* `Bundle.covariantExteriorWithin_eq_alternatize`: covariant exterior derivative via alternation,
  using any torsion-free tangent connection.

No completeness assumptions needed.
-/

public section

noncomputable section

open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {X E U V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [Space X] [Model X E]
  {p : ℕ} {s : Set X} {x : X}

namespace Alternating

lemma hasFDerivAt_pull (g : E →L[ℝ] U) (a : Alternating U V p) :
    HasFDerivAt (fun h => pull h a) (a.fderivCompContinuousLinearMap g) g := by
  simpa only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.comp_id] using!
    (hasFDerivAt_const a g).continuousAlternatingMapCompContinuousLinearMap
      (hasFDerivAt_id (𝕜 := ℝ) g)

lemma fderiv_pullL_apply (g dg : E →L[ℝ] U) (a : Alternating U V p) :
    (fderiv ℝ (pullL (V := V) (n := p)) g) dg a = a.fderivCompContinuousLinearMap g dg := by
  have h := ((contDiff_pullL (k := 1) (V := V) (n := p)).differentiable one_ne_zero g).hasFDerivAt
  exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ (Alternating E V p) a).hasFDerivAt.comp g
    h).unique (hasFDerivAt_pull g a)) dg

end Alternating

namespace VectorConnection
variable (A : VectorConnection X U) (B : VectorConnection X V)

lemma alt_apply' (x : X) (z : E) (a : Alternating U V p) :
    VectorConnection.alt A B p x z a =
      Alternating.map (B x z) a -
      a.fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ U) (A x z) := by
  rw [← Alternating.fderiv_pullL_apply]
  rfl

lemma alt_apply (x : X) (z : E) (a : Alternating U V p) (v : Fin p → U) :
    VectorConnection.alt A B p x z a v = B x z (a v) - ∑ i, a (Function.update v i (A x z (v i))) := by
  rw [alt_apply', ContinuousAlternatingMap.sub_apply, Alternating.map_apply,
      ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => congrArg a (funext fun j => ?_))
  by_cases h : j = i
  · subst j; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]; rfl

lemma alt_of0 (x : X) (z : E) (a : V) :
    VectorConnection.alt A B 0 x z (Alternating.of0 a) = Alternating.of0 (B x z a) := by
  ext v
  rw [alt_apply, Fin.sum_univ_zero, sub_zero]
  rfl

lemma alt_of1 (x : X) (z : E) (a : U →L[ℝ] V) :
    VectorConnection.alt A B 1 x z (Alternating.of1 a) = Alternating.of1 (A.hom B x z a) := by
  ext v
  rw [alt_apply, Fin.sum_univ_one, Alternating.of1_apply, Alternating.of1_apply, Function.update_self]
  rfl

end VectorConnection

namespace Bundle

open ContinuousAlternatingMap in
/-- The covariant exterior derivative is the alternation of the covariant derivative
for any torsion-free tangent connection. More precisely, this is a pointwise
statement requiring only symmetry of the tangent connection-form at that point. -/
lemma covariantExteriorWithin_eq_alternatize (P : VectorBundle X V) (K : VectorConnection X E)
    (A : VectorConnection X V)
    (α : Form X V p) (s : Set X) (x : X) (h : ∀ v w, K x v w = K x w v) :
    P.covariantExteriorWithin A α s x =
      alternatizeUncurryFin ((P.forms p).covariantDerivativeWithin (VectorConnection.alt K A p) α s x) := by
  have hop : (VectorConnection.alt K A p x).flip (α x) =
      (Alternating.mapL (E := E) (U := V) (V := V) (n := p)).flip (α x) ∘L A x -
      (α x).fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E) ∘L K x :=
    ContinuousLinearMap.ext fun z => K.alt_apply' A x z (α x)
  rw [covariantDerivativeWithin, hop, ← alternatizeUncurryFinCLM_apply, map_add, map_sub]
  simp only [alternatizeUncurryFinCLM_apply]
  rw [alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero _ _ h, sub_zero,
    Alternating.alternatingUncurry_map]
  rfl

variable {P : VectorBundle X U} {Q : VectorBundle X V}

private lemma covariantDerivativeWithin_alternatingTensors_post
    {A : VectorConnection X U} {B : VectorConnection X V}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (e : U ≃ₗᵢ[ℝ] V)
    (h : ∀ y u, (Q.frame x y).symm (e u) = e ((P.frame x y).symm u))
    (h' : ∀ z u, B x z (e u) = e (A x z u))
    (a : X → U) (z : E) :
    Q.covariantDerivativeWithin B (fun y => e (a y)) s x z = e (P.covariantDerivativeWithin A a s x z) := by
  simp only [covariantDerivativeWithin, add_apply, ContinuousLinearMap.flip_apply,
    h, h', map_add]
  refine congrArg (· + _) ?_
  exact DFunLike.congr_fun (e.comp_fderivWithin
    (f := fun v => (P.frame x (inverseCoord x v)).symm (a (inverseCoord x v))) (hs x hx)) z

lemma covariantDerivativeWithin_alternatingTensors_of0 (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (P : VectorBundle X U) (Q : VectorBundle X V) (A : VectorConnection X U) (B : VectorConnection X V)
    (a : X → V) (z : E) :
    (P.alternatingTensors Q 0).covariantDerivativeWithin (VectorConnection.alt A B 0) (fun y => Alternating.of0 (a y)) s x z =
      Alternating.of0 (Q.covariantDerivativeWithin B a s x z) :=
  covariantDerivativeWithin_alternatingTensors_post hx hs Alternating.equiv0 (fun _ _ => rfl) (A.alt_of0 B x) a z

lemma covariantDerivativeWithin_alternatingTensors_to0 (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (P : VectorBundle X U) (Q : VectorBundle X V) (A : VectorConnection X U) (B : VectorConnection X V)
    (a : X → Alternating U V 0) (z : E) :
    Q.covariantDerivativeWithin B (fun y => Alternating.to0 (a y)) s x z =
      Alternating.to0 ((P.alternatingTensors Q 0).covariantDerivativeWithin (VectorConnection.alt A B 0) a s x z) := by
  rw [← Alternating.to0_of0 (E := U) (Q.covariantDerivativeWithin B _ s x z), ← covariantDerivativeWithin_alternatingTensors_of0 hx hs P Q A B]
  simp only [Alternating.of0_to0]

lemma covariantDerivativeWithin_alternatingTensors_of1 (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (P : VectorBundle X U) (Q : VectorBundle X V) (A : VectorConnection X U) (B : VectorConnection X V)
    (a : X → U →L[ℝ] V) (z : E) :
    (P.alternatingTensors Q 1).covariantDerivativeWithin (VectorConnection.alt A B 1) (fun y => Alternating.of1 (a y)) s x z =
      Alternating.of1 ((P.hom Q).covariantDerivativeWithin (A.hom B) a s x z) :=
  covariantDerivativeWithin_alternatingTensors_post hx hs Alternating.equiv1 (fun _ _ => rfl) (A.alt_of1 B x) a z

lemma covariantDerivativeWithin_alternatingTensors_to1 (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (P : VectorBundle X U) (Q : VectorBundle X V) (A : VectorConnection X U) (B : VectorConnection X V)
    (a : X → Alternating U V 1) (z : E) :
    (P.hom Q).covariantDerivativeWithin (A.hom B) (fun y => Alternating.to1 (a y)) s x z =
      Alternating.to1 ((P.alternatingTensors Q 1).covariantDerivativeWithin (VectorConnection.alt A B 1) a s x z) := by
  rw [← Alternating.to1_of1 (E := U) ((P.hom Q).covariantDerivativeWithin (A.hom B) _ s x z), ← covariantDerivativeWithin_alternatingTensors_of1 hx hs P Q A B]
  simp only [Alternating.of1_to1]

variable [RegularModel X 1]

private lemma diff_alternatingTensors_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {a : X → Alternating U V p} {v : X → Fin p → U}
    (ha : SmoothWithin 1 a s x) (hv : ∀ i, SmoothWithin 1 (fun y => v y i) s x) (z : E) :
    diffWithin (fun y => a y (v y)) s x z = diffWithin a s x z (v x) +
      ∑ i, a x (Function.update (v x) i (diffWithin (fun y => v y i) s x z)) := by
  have h := fderivWithin_continuousAlternatingMap_apply_apply
    (f := fun y => a (inverseCoord x y)) (g := fun i y => v (inverseCoord x y) i)
    ha.hasFDerivWithinAt_inChart.differentiableWithinAt
    (fun i => (hv i).hasFDerivWithinAt_inChart.differentiableWithinAt)
    (hs x hx) z
  rw [inverseCoord_coord_self] at h
  exact h

/-- Covariant Leibniz rule, differentiating a tensor applied to sections. -/
lemma covariantDerivativeWithin_alternatingTensors_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    {a : X → Alternating U V p} {v : X → Fin p → U}
    (ha : (P.alternatingTensors Q p).SmoothSectionWithin 1 a s x) (hv : ∀ i, P.SmoothSectionWithin 1 (fun y => v y i) s x)
    (A : VectorConnection X U) (B : VectorConnection X V) (z : E) :
    Q.covariantDerivativeWithin B (fun y => a y (v y)) s x z =
      (P.alternatingTensors Q p).covariantDerivativeWithin (VectorConnection.alt A B p) a s x z (v x) +
      ∑ i, a x (Function.update (v x) i (P.covariantDerivativeWithin A (fun y => v y i) s x z)) := by
  let a₀ y := ((P.alternatingTensors Q p).frame x y).symm (a y)
  let v₀ y i := (P.frame x y).symm (v y i)
  have e : (fun y => (Q.frame x y).symm (a y (v y))) = fun y => a₀ y (v₀ y) := by
    funext y
    simp [a₀, v₀]
  have h := diff_alternatingTensors_apply hx hs (a := a₀) (v := v₀) ha hv z
  have ea : a₀ x = a x := by unfold a₀; rw [frame_alternatingTensors, hP, hQ]; rfl
  have ev : v₀ x = v x := by funext i; unfold v₀; rw [hP]; rfl
  rw [ea, ev] at h
  simp only [covariantDerivativeWithin, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousAlternatingMap.add_apply, VectorConnection.alt_apply,
    ContinuousAlternatingMap.map_update_add, Finset.sum_add_distrib, e, h]
  dsimp [a₀, v₀]
  abel

/-- Test a proposed value of ∇a against regular tuples of sections. -/
lemma covariantDerivativeWithin_alternatingTensors_eq_of_apply (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    {a : X → Alternating U V p} (ha : (P.alternatingTensors Q p).SmoothSectionWithin 1 a s x)
    {A : VectorConnection X U} {B : VectorConnection X V} {z : E} {L : Alternating U V p}
    (h : ∀ v : X → Fin p → U, (∀ i, P.SmoothSectionWithin 1 (fun y => v y i) s x) →
      Q.covariantDerivativeWithin B (fun y => a y (v y)) s x z = L (v x) +
      ∑ i, a x (Function.update (v x) i (P.covariantDerivativeWithin A (fun y => v y i) s x z))) :
    (P.alternatingTensors Q p).covariantDerivativeWithin (VectorConnection.alt A B p) a s x z = L := by
  ext u
  let v y i := P.frame x y (u i)
  have hv i : P.SmoothSectionWithin 1 (fun y => v y i) s x := by
    unfold SmoothSectionWithin v
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact smoothWithin_const
  have ev : v x = u := by funext i; unfold v; rw [hP]; rfl
  rw [← ev]
  exact add_right_cancel ((covariantDerivativeWithin_alternatingTensors_apply hx hs hP hQ (v := v) ha hv A B z).symm.trans (h v hv))

lemma covariantDerivativeWithin_alternatingTensors_contract (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    {a : X → Alternating U V (p+1)} {v : X → U}
    (hv : P.SmoothSectionWithin 1 v s x) (ha : (P.alternatingTensors Q (p+1)).SmoothSectionWithin 1 a s x)
    (A : VectorConnection X U) (B : VectorConnection X V) (z : E) :
    (P.alternatingTensors Q p).covariantDerivativeWithin (VectorConnection.alt A B p) (fun y => Alternating.contract (v y) (a y)) s x z =
      Alternating.contract (P.covariantDerivativeWithin A v s x z) (a x) +
      Alternating.contract (v x) ((P.alternatingTensors Q (p+1)).covariantDerivativeWithin (VectorConnection.alt A B (p+1)) a s x z) := by
  refine covariantDerivativeWithin_alternatingTensors_eq_of_apply hx hs hP hQ (hv.alternatingTensors_contract ha) fun w hw => ?_
  have hw' i : P.SmoothSectionWithin 1 (fun y => (Fin.cons (v y) (w y) : Fin (p+1) → U) i) s x := by
    cases i using Fin.cases
    · exact hv
    · exact hw _
  simp only [ContinuousAlternatingMap.add_apply, Alternating.contract_apply]
  rw [covariantDerivativeWithin_alternatingTensors_apply hx hs hP hQ ha hw' A B, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, Fin.cons_update]
  rw [← add_assoc, add_comm _ ((a x) (Fin.cons (P.covariantDerivativeWithin A v s x z) _))]

end Bundle

end Yamabe.Manifolds

end

end

end OAI
