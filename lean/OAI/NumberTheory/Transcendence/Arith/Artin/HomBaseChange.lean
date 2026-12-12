module

public import OAI.NumberTheory.Transcendence.Arith.Artin.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Equivariant Hom and extension of scalars

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)
variable [IsTopologicalGroup G]
  (L : Type) [Field L] [Algebra k L]

open scoped TensorProduct

def tensorHomLinear :
    L ⊗[k] (A.Hom B) →ₗ[L] L ⊗[k] A.V →ₗ[L] L ⊗[k] B.V :=
  LinearMap.liftBaseChange L (LinearMap.baseChangeHom k L A.V B.V ∘ₗ
    IntertwiningMap.toLinearMapl A.ρ B.ρ)

omit [IsTopologicalGroup G] in
@[simp] lemma tensorHomLinear_tmul (c : L) (f : A.Hom B) :
    A.tensorHomLinear B L (c ⊗ₜ f) = c • f.toLinearMap.baseChange L := by
  rw [tensorHomLinear, LinearMap.liftBaseChange_tmul]
  rfl

def tensorHom : L ⊗[k] (A.Hom B) →ₗ[L] (A.baseChange L).Hom (B.baseChange L) where
  toFun x := ⟨A.tensorHomLinear B L x, by
    intro g
    induction x with
    | add x y ih ih' =>
      rw [map_add, LinearMap.add_comp, ih, ih', LinearMap.comp_add]
    | tmul c f =>
      rw [tensorHomLinear_tmul, baseChange_ρ, baseChange_ρ,
        LinearMap.smul_comp, LinearMap.comp_smul,
        ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, f.isIntertwining']⟩
  map_add' x y := IntertwiningMap.ext ((A.tensorHomLinear B L).map_add x y)
  map_smul' c x := IntertwiningMap.ext ((A.tensorHomLinear B L).map_smul c x)

section
open TensorProduct
variable {ι : Type} [DecidableEq ι] (b : Module.Basis ι k L)

private theorem tensorHom_coeff (x : L ⊗[k] A.Hom B) (i : ι) (v : A.V) :
    equivFinsuppOfBasisLeft b (A.tensorHom B L x (1 ⊗ₜ[k] v)) i =
      (equivFinsuppOfBasisLeft b x i) v := by
  change equivFinsuppOfBasisLeft b (A.tensorHomLinear B L x (1 ⊗ₜ v)) i = _
  induction x with
  | add x y ih ih' => simp [ih, ih']
  | tmul c f =>
    rw [tensorHomLinear_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      smul_tmul', smul_eq_mul, mul_one,
      equivFinsuppOfBasisLeft_apply_tmul_apply, equivFinsuppOfBasisLeft_apply_tmul_apply]
    rfl

private theorem coeff_rho (g : G) (x : L ⊗[k] B.V) (i : ι) :
    equivFinsuppOfBasisLeft b ((B.baseChange L).ρ g x) i =
      B.ρ g (equivFinsuppOfBasisLeft b x i) := by
  induction x with
  | add x y ih ih' => simp [ih, ih']
  | tmul c v =>
    rw [baseChange_ρ, LinearMap.baseChange_tmul, equivFinsuppOfBasisLeft_apply_tmul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]

include b in
private theorem lift_coeff (F : (A.baseChange L).Hom (B.baseChange L)) :
    ∃ y : ι →₀ (A.Hom B), ∀ i v, y i v = equivFinsuppOfBasisLeft b (F (1 ⊗ₜ v)) i := by
  let F' : L ⊗[k] A.V →ₗ[L] L ⊗[k] B.V := F.toLinearMap
  let u : A.V →ₗ[k] ι →₀ B.V :=
    (equivFinsuppOfBasisLeft b).toLinearMap ∘ₗ F'.restrictScalars k ∘ₗ
      TensorProduct.mk k L A.V 1
  let y (i : ι) : A.Hom B :=
    ⟨Finsupp.lapply i ∘ₗ u, fun g => LinearMap.ext fun v => by
      change equivFinsuppOfBasisLeft b (F (1 ⊗ₜ A.ρ g v)) i = _
      have : (1 : L) ⊗ₜ[k] A.ρ g v = (A.baseChange L).ρ g (1 ⊗ₜ v) := by
        rw [baseChange_ρ, LinearMap.baseChange_tmul]
      rw [this, F.isIntertwining, coeff_rho]
      rfl⟩
  refine ⟨Finsupp.ofSupportFinite y ?_, fun _ _ => rfl⟩
  let a := Module.finBasis k A.V
  refine Set.Finite.subset (Set.finite_iUnion (fun j => (u (a j)).support.finite_toSet)) ?_
  intro i hi
  by_contra h
  refine hi (IntertwiningMap.ext (a.ext fun j => ?_))
  exact Finsupp.notMem_support_iff.mp (fun h' => h (Set.mem_iUnion.mpr ⟨j,h'⟩))


theorem tensorHom_bijective : Function.Bijective (A.tensorHom B L) := by
  classical
  let b := Module.Free.chooseBasis k L
  constructor
  · intro x y h
    refine (equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => DFunLike.ext _ _ fun v => ?_)
    rw [← tensorHom_coeff, ← tensorHom_coeff, h]
  intro F
  obtain ⟨y,hy⟩ := lift_coeff A B L b F
  obtain ⟨x,rfl⟩ := (equivFinsuppOfBasisLeft b).surjective y
  refine ⟨x, DFunLike.ext _ _ fun v => ?_⟩
  change L ⊗[k] A.V at v
  induction v with
  | add v w ih ih' => rw [map_add, map_add, ih, ih']
  | tmul c v =>
    rw [show c ⊗ₜ[k] v = c • ((1 : L) ⊗ₜ[k] v) by simp [smul_tmul'], map_smul, map_smul]
    congr 1
    refine (equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
    rw [tensorHom_coeff, hy]

end

/-- Equivariant Hom commutes with extension of scalars. -/
def baseChangeHomEquiv :
    L ⊗[k] (A.Hom B) ≃ₗ[L] (A.baseChange L).Hom (B.baseChange L) :=
  LinearEquiv.ofBijective _ (A.tensorHom_bijective B L)

@[simp] lemma baseChangeHomEquiv_tmul (c : L) (f : A.Hom B) :
    (A.baseChangeHomEquiv B L (c ⊗ₜ f)).toLinearMap = c • f.toLinearMap.baseChange L :=
  tensorHomLinear_tmul ..

@[simp] lemma baseChangeHomEquiv_tmul_apply (c : L) (f : A.Hom B) (x : L ⊗[k] A.V) :
    A.baseChangeHomEquiv B L (c ⊗ₜ f) x = c • f.toLinearMap.baseChange L x :=
  DFunLike.congr_fun (A.baseChangeHomEquiv_tmul B L c f) x

@[simp] theorem pair_baseChange : (A.baseChange L).pair (B.baseChange L) = A.pair B :=
  (A.baseChangeHomEquiv B L).finrank_eq.symm.trans Module.finrank_baseChange

end Artin

end OAI.NumberTheory.Transcendence
