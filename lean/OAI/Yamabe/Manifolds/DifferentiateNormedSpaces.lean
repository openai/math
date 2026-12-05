module
public import OAI.Yamabe.Manifolds.DifferentiateBasic
public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Manifolds.Smooth.Operations
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace OAI

/-!
# Computing vector-valued derivatives
-/

public section
noncomputable section

open Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {X D : Type*} [TopologicalSpace X] [Space X] [Model X D]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {s : Set X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Bridge via `HasFDerivWithinAt` -/

lemma diffWithin_eq_apply {f : X → E} {L : D →L[ℝ] E}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (h : HasFDerivWithinAt (fun z => f (inverseCoord x z)) L (leafTargetOn x s) (coord x x)) (v : D) :
    diffWithin f s x v = L v :=
  congrArg (fun L : D →L[ℝ] E => L v) (diffWithin_eq (hs.uniqueDiffWithinLeaf hx) h)

variable [RegularModel X 1]

lemma SmoothWithin.deriv_inverseCoord {f : X → E} (hf : SmoothWithin 1 f s x) :
    HasFDerivWithinAt (fun z => f (inverseCoord x z)) (diffWithin f s x) (leafTargetOn x s) (coord x x) :=
  hf.hasFDerivWithinAt_inChart

lemma diffWithin_post_apply {f : X → E} {g : E → F} {L : E →L[ℝ] F}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (h : HasFDerivAt g L (f x)) (v : D) :
    diffWithin (fun y => g (f y)) s x v = L (diffWithin f s x v) := by
  have h' : HasFDerivAt g L (f (inverseCoord x (coord x x))) := by
    rwa [inverseCoord_coord_self]
  exact diffWithin_eq_apply (f := fun y => g (f y)) hx hs
    (h'.comp_hasFDerivWithinAt (f := fun z => f (inverseCoord x z)) _ hf.deriv_inverseCoord) v

lemma diffWithin_bilinear_apply {f : X → E} {g : X → F}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x)
    (B : E →L[ℝ] F →L[ℝ] G) (v : D) :
    diffWithin (fun y => B (f y) (g y)) s x v =
      B (f x) (diffWithin g s x v) + B (diffWithin f s x v) (g x) := by
  have h := B.hasFDerivWithinAt_of_bilinear hf.deriv_inverseCoord hg.deriv_inverseCoord
  rw [inverseCoord_coord_self] at h
  exact diffWithin_eq_apply (f := fun y => B (f y) (g y)) hx hs h v

/-! ## Continuous linear maps -/

@[dy 1100]
lemma diffWithin_clm_apply {f : X → E}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (L : E →L[ℝ] F) (v : D) :
    diffWithin (fun y => L (f y)) s x v = L (diffWithin f s x v) :=
  diffWithin_post_apply hx hs hf L.hasFDerivAt v

@[dy]
lemma diffWithin_clm_apply_apply {f : X → E →L[ℝ] F} {g : X → E}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (v : D) :
    diffWithin (fun y => f y (g y)) s x v =
      f x (diffWithin g s x v) + diffWithin f s x v (g x) :=
  diffWithin_bilinear_apply hx hs hf hg (.id ℝ (E →L[ℝ] F)) v

@[dy 1100]
lemma diffWithin_clm_apply_const_apply {f : X → E →L[ℝ] F}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (c : E) (v : D) :
    diffWithin (fun y => f y c) s x v = diffWithin f s x v c :=
  diffWithin_clm_apply hx hs hf (.apply ℝ F c) v

@[dy 900]
lemma diffWithin_addCont_apply {A : Type*} [FunLike A E F]
    [AddMonoidHomClass A E F] [ContinuousMapClass A E F]
    {f : X → E} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (a : A) (v : D) :
    diffWithin (fun y => a (f y)) s x v = a (diffWithin f s x v) :=
  diffWithin_clm_apply hx hs hf
    ((AddMonoidHomClass.toAddMonoidHom a).toRealLinearMap (map_continuous a)) v

@[dy]
lemma diffWithin_clm_comp_apply {f : X → F →L[ℝ] G} {g : X → E →L[ℝ] F}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (v : D) :
    diffWithin (fun y => (f y).comp (g y)) s x v =
      (f x).comp (diffWithin g s x v) + (diffWithin f s x v).comp (g x) :=
  diffWithin_bilinear_apply hx hs hf hg (.compL ℝ E F G) v

@[dy 1100]
lemma diffWithin_clm_comp_const_apply {f : X → F →L[ℝ] G}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (L : E →L[ℝ] F) (v : D) :
    diffWithin (fun y => (f y).comp L) s x v = (diffWithin f s x v).comp L :=
  diffWithin_clm_apply hx hs hf ((ContinuousLinearMap.compL ℝ E F G).flip L) v

@[dy 1100]
lemma diffWithin_const_clm_comp_apply {f : X → E →L[ℝ] F}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (L : F →L[ℝ] G) (v : D) :
    diffWithin (fun y => L.comp (f y)) s x v = L.comp (diffWithin f s x v) :=
  diffWithin_clm_apply hx hs hf (.compL ℝ E F G L) v

/-! ## Additive structure -/

section
variable {f g : X → E}

@[dy]
lemma diffWithin_add_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (v : D) :
    diffWithin (fun y => f y + g y) s x v = diffWithin f s x v + diffWithin g s x v :=
  diffWithin_eq_apply (f := fun y => f y + g y) hx hs (hf.deriv_inverseCoord.add hg.deriv_inverseCoord) v

@[dy]
lemma diffWithin_sub_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (v : D) :
    diffWithin (fun y => f y - g y) s x v = diffWithin f s x v - diffWithin g s x v :=
  diffWithin_eq_apply (f := fun y => f y - g y) hx hs (hf.deriv_inverseCoord.sub hg.deriv_inverseCoord) v

omit [RegularModel X 1]

@[dy]
lemma diffWithin_neg_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (v : D) :
    diffWithin (fun y => -f y) s x v = -diffWithin f s x v :=
  congrArg (fun L : D →L[ℝ] E => L v)
    (fderivWithin_fun_neg (f := fun z => f (inverseCoord x z)) (hs.uniqueDiffWithinLeaf hx))

@[dy 1100]
lemma diffWithin_add_const_apply (c : E) (v : D) :
    diffWithin (fun y => f y + c) s x v = diffWithin f s x v :=
  congrArg (fun L : D →L[ℝ] E => L v)
    (fderivWithin_add_const (f := fun z => f (inverseCoord x z)) c)

@[dy 1100]
lemma diffWithin_sub_const_apply (c : E) (v : D) :
    diffWithin (fun y => f y - c) s x v = diffWithin f s x v :=
  congrArg (fun L : D →L[ℝ] E => L v)
    (fderivWithin_sub_const (f := fun z => f (inverseCoord x z)) c)

@[dy 1100]
lemma diffWithin_const_add_apply (c : E) (v : D) :
    diffWithin (fun y => c + f y) s x v = diffWithin f s x v :=
  congrArg (fun L : D →L[ℝ] E => L v)
    (fderivWithin_const_add (f := fun z => f (inverseCoord x z)) c)

@[dy 1100]
lemma diffWithin_const_sub_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (c : E) (v : D) :
    diffWithin (fun y => c - f y) s x v = -diffWithin f s x v :=
  congrArg (fun L : D →L[ℝ] E => L v)
    (fderivWithin_const_sub (f := fun z => f (inverseCoord x z)) (hs.uniqueDiffWithinLeaf hx) c)

end

@[dy]
lemma diffWithin_sum_apply {ι : Type*} {f : ι → X → E} {t : Finset ι}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : ∀ i ∈ t, SmoothWithin 1 (f i) s x) (v : D) :
    diffWithin (fun y => ∑ i ∈ t, f i y) s x v = ∑ i ∈ t, diffWithin (f i) s x v := by
  rw [← sum_apply]
  exact diffWithin_eq_apply hx hs
    (.fun_sum (A := fun i z => f i (inverseCoord x z))
      fun i hi => (hf i hi).deriv_inverseCoord) v

/-! ## Multiplication -/

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : X → A}

@[dy]
lemma diffWithin_mul_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (v : D) :
    diffWithin (fun y => f y * g y) s x v =
      f x * diffWithin g s x v + diffWithin f s x v * g x :=
  diffWithin_bilinear_apply hx hs hf hg (.mul ℝ A) v

@[dy 1100]
lemma diffWithin_mul_const_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (c : A) (v : D) :
    diffWithin (fun y => f y * c) s x v = diffWithin f s x v * c :=
  diffWithin_clm_apply hx hs hf ((ContinuousLinearMap.mul ℝ A).flip c) v

@[dy 1100]
lemma diffWithin_const_mul_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (c : A) (v : D) :
    diffWithin (fun y => c * f y) s x v = c * diffWithin f s x v :=
  diffWithin_clm_apply hx hs hf (.mul ℝ A c) v

variable [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E]

@[dy]
lemma diffWithin_smul_apply {g : X → E} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (v : D) :
    diffWithin (fun y => f y • g y) s x v =
      f x • diffWithin g s x v + diffWithin f s x v • g x :=
  diffWithin_bilinear_apply hx hs hf hg (.lsmul ℝ A) v

@[dy 1100]
lemma diffWithin_smul_const_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (c : E) (v : D) :
    diffWithin (fun y => f y • c) s x v = diffWithin f s x v • c :=
  diffWithin_clm_apply hx hs hf ((ContinuousLinearMap.lsmul ℝ A).flip c) v

end

@[dy 1100]
lemma diffWithin_const_smul_apply {R : Type*} [DistribSMul R E]
    [SMulCommClass ℝ R E] [ContinuousConstSMul R E]
    {f : X → E} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (c : R) (v : D) :
    diffWithin (fun y => c • f y) s x v = c • diffWithin f s x v :=
  diffWithin_clm_apply hx hs hf (c • ContinuousLinearMap.id ℝ E) v

/-! ## Powers and quotients -/

@[dy]
lemma diffWithin_pow_apply {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f : X → A} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (n : ℕ) (v : D) :
    diffWithin (fun y => f y ^ n) s x v =
      (n : A) * f x ^ (n-1) * diffWithin f s x v := by
  rw [← nsmul_eq_mul]
  exact diffWithin_post_apply hx hs hf (hasFDerivAt_pow n) v

section
variable {A : Type*} [NormedField A] [NormedAlgebra ℝ A] {f g : X → A}

@[dy]
lemma diffWithin_inv_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (h : f x ≠ 0) (v : D) :
    diffWithin (fun y => (f y)⁻¹) s x v = -(diffWithin f s x v) / f x ^ 2 := by
  have hd : diffWithin (fun y => (f y)⁻¹) s x v =
      -((f x)⁻¹ * diffWithin f s x v * (f x)⁻¹) :=
    diffWithin_post_apply hx hs hf (hasFDerivAt_inv' h) v
  rw [hd, div_eq_mul_inv, ← inv_pow]
  ring

@[dy]
lemma diffWithin_div_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (h : g x ≠ 0) (v : D) :
    diffWithin (fun y => f y / g y) s x v =
      (diffWithin f s x v * g x - f x * diffWithin g s x v) / g x ^ 2 := by
  simp only [div_eq_mul_inv]
  rw [diffWithin_mul_apply hx hs hf (hg.inv h), diffWithin_inv_apply hx hs hg h]
  field_simp
  ring

@[dy 1100]
lemma diffWithin_div_const_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (c : A) (v : D) :
    diffWithin (fun y => f y / c) s x v = diffWithin f s x v / c := by
  simp only [div_eq_mul_inv]
  exact diffWithin_mul_const_apply hx hs hf _ _

end

end Yamabe.Manifolds

end

end

end OAI
