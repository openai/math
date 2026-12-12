module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Tensor inverse to a pairing

Record the triangle identities between a pairing and a tensor candidate
for coevaluation; these imply perfectness.
-/

@[expose] public section
noncomputable section

open Module Function

namespace TensorProduct

variable {R M N M' N' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- Evaluate a functional on the first factor.
Definitional match to `sliceL` in Geo/PD. -/
def sliceFirst : M ⊗[R] N →ₗ[R] Module.Dual R M →ₗ[R] N :=
  dualTensorHom R _ N ∘ₗ (Module.Dual.eval R M).rTensor N

/-- Evaluate a functional on the second factor. -/
def sliceLast : M ⊗[R] N →ₗ[R] Module.Dual R N →ₗ[R] M :=
  sliceFirst ∘ₗ (TensorProduct.comm R M N).toLinearMap

@[simp] lemma sliceFirst_tmul (x : M) (y : N) (f : Module.Dual R M) :
    sliceFirst (x ⊗ₜ[R] y) f = f x • y := rfl

@[simp] lemma sliceLast_tmul (x : M) (y : N) (g : Module.Dual R N) :
    sliceLast (x ⊗ₜ[R] y) g = g y • x := rfl

variable (t : M ⊗[R] N)

@[simp] lemma sliceFirst_comm : sliceFirst (TensorProduct.comm R M N t) = sliceLast t := rfl

@[simp] lemma sliceLast_comm : sliceLast (TensorProduct.comm R M N t) = sliceFirst t := by
  rw [← sliceFirst_comm,comm_comm]

lemma slice_exchange (f : Module.Dual R M) (g : Module.Dual R N) :
    f (sliceLast t g) = g (sliceFirst t f) := by
  induction t with
  | tmul => simp [mul_comm]
  | add _ _ i j => simp [i,j]

lemma sliceLast_map (a : M →ₗ[R] M') (b : N →ₗ[R] N') (g : Module.Dual R N') :
    sliceLast (map a b t) g = a (sliceLast t (g ∘ₗ b)) := by
  induction t with
  | tmul => simp
  | add _ _ i j => simp [i,j]

lemma sliceFirst_map (a : M →ₗ[R] M') (b : N →ₗ[R] N') (f : Module.Dual R M') :
    sliceFirst (map a b t) f = b (sliceFirst t (f ∘ₗ a)) := by
  induction t with
  | tmul => simp
  | add _ _ i j => simp [i,j]

/-- `t` is inverse to `p`. -/
structure IsInverse (p : M →ₗ[R] N →ₗ[R] R) (t : M ⊗[R] N) : Prop where
  left (x : M) : sliceLast t (p x) = x
  right (y : N) : sliceFirst t (p.flip y) = y

namespace IsInverse

variable {t} {p : M →ₗ[R] N →ₗ[R] R} (h : IsInverse p t)
include h

lemma flip : IsInverse p.flip (TensorProduct.comm R M N t) :=
  ⟨fun y => by rw [sliceLast_comm,h.right], h.left⟩

lemma apply_sliceLast (g : Module.Dual R N) : p (sliceLast t g) = g :=
  LinearMap.ext fun y =>
    (slice_exchange t (p.flip y) g).trans (congrArg g (h.right y))

lemma apply_sliceFirst (f : Module.Dual R M) : p.flip (sliceFirst t f) = f := by
  simpa only [sliceLast_comm] using h.flip.apply_sliceLast f

lemma bijective_left : Bijective p :=
  ⟨LeftInverse.injective h.left, fun _ => ⟨_,h.apply_sliceLast _⟩⟩

lemma bijective_right : Bijective p.flip :=
  h.flip.bijective_left

lemma isPerfPair : p.IsPerfPair :=
  ⟨h.bijective_left,h.bijective_right⟩

lemma bijective_sliceLast : Bijective (sliceLast t) :=
  ⟨LeftInverse.injective h.apply_sliceLast, fun _ => ⟨_,h.left _⟩⟩

lemma bijective_sliceFirst : Bijective (sliceFirst t) :=
  ⟨LeftInverse.injective h.apply_sliceFirst, fun _ => ⟨_,h.right _⟩⟩

lemma map (a : M →ₗ[R] M') (b : N →ₗ[R] N') (ha : Surjective a) (hb : Surjective b)
    {q : M' →ₗ[R] N' →ₗ[R] R} (sq : ∀ x y, q (a x) (b y) = p x y) :
    IsInverse q (TensorProduct.map a b t) where
  left x := by
    obtain ⟨x,rfl⟩ := ha x
    have e : q (a x) ∘ₗ b = p x := LinearMap.ext (sq x)
    rw [sliceLast_map,e,h.left]
  right y := by
    obtain ⟨y,rfl⟩ := hb y
    have e : q.flip (b y) ∘ₗ a = p.flip y := LinearMap.ext fun _ => sq _ _
    rw [sliceFirst_map,e,h.right]

lemma smul (r s : R) (e : r*s = 1) : IsInverse (r • p) (s • t) where
  left x := by
    simp only [map_smul, LinearMap.smul_apply, h.left, smul_smul, e, one_smul]
  right y := by
    change sliceFirst (s • t) (r • p.flip y) = _
    simp only [map_smul, LinearMap.smul_apply, h.right, smul_smul, e, one_smul]

lemma finite_left : Module.Finite R M := by
  classical
  obtain ⟨k,a,b,rfl⟩ := exists_sum_tmul_eq t
  refine ⟨Finset.univ.image a, top_unique fun x _ => ?_⟩
  rw [← h.left x, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [sliceLast_tmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma finite_right : Module.Finite R N :=
  h.flip.finite_left

variable {a : M →ₗ[R] M} {b : N →ₗ[R] N} {r : R}
  (hr : IsUnit r) (e : TensorProduct.map a b t = r • t)
include hr e

omit hr in
private lemma aux_map (x : M) :
    a (sliceLast t ((p x) ∘ₗ b)) = r • x := by
  rw [← sliceLast_map,e,map_smul,LinearMap.smul_apply,h.left]

lemma bijective_left_of_map_eq_smul : Bijective a := by
  have := h.finite_left
  apply OrzechProperty.bijective_of_surjective_endomorphism
  intro x
  obtain ⟨s,f⟩ := hr.exists_left_inv
  exact ⟨s • sliceLast t ((p x) ∘ₗ b),
    by rw [map_smul,h.aux_map e,smul_smul,f,one_smul]⟩

lemma bijective_right_of_map_eq_smul : Bijective b :=
  h.flip.bijective_left_of_map_eq_smul (b := a) hr (by rw [map_comm,e,map_smul])

lemma of_map_eq_smul (x : M) (y : N) :
    p (a x) (b y) = r * p x y := by
  have eq : sliceLast t ((p (a x)) ∘ₗ b) = r • x := by
    apply (h.bijective_left_of_map_eq_smul hr e).1
    rw [h.aux_map e, map_smul]
  have hp := h.apply_sliceLast ((p (a x)) ∘ₗ b)
  rw [eq,map_smul] at hp
  exact DFunLike.congr_fun hp.symm y

end IsInverse
end TensorProduct
