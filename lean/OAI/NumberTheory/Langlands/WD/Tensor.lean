module

public import OAI.NumberTheory.Langlands.WD.Sums
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tensor products of pairs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (A B C D : WD k W)

open scoped TensorProduct

theorem ρ_tensor_tmul (g : W) (x : A) (y : B) :
    (A.tensor B).r.ρ g (x ⊗ₜ[k] y) = (A.r.ρ g x) ⊗ₜ[k] (B.r.ρ g y) := rfl

/-- To check compatibility with monodromy of a map out of a tensor product,
suffices to test the Leibniz rule on pure tensors. -/
theorem map_N_tensor (f : (A.tensor B) →ₗ[k] C)
    (h : ∀ x y, f (A.N x ⊗ₜ[k] y) + f (x ⊗ₜ[k] B.N y) = C.N (f (x ⊗ₜ[k] y))) (z) :
    f ((A.tensor B).N z) = C.N (f z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  | tmul _ _ => rw [N_tensor_tmul, map_add, h]

section

variable {A B C D}

theorem Hom.ext_tensor {f g : (A.tensor B).Hom C}
    (h : ∀ x y, f (x ⊗ₜ[k] y) = g (x ⊗ₜ[k] y)) : f = g :=
  toLinearMap_injective (TensorProduct.ext' h)

def Hom.tensorMap (f : A.Hom B) (g : C.Hom D) : (A.tensor C).Hom (B.tensor D) where
  r := f.r.tensorMap g.r
  map_N' := map_N_tensor A C (B.tensor D) (f.r.tensorMap g.r).toLinearMap fun x y => by
    change f (A.N x) ⊗ₜ[k] g y + f x ⊗ₜ[k] g (C.N y) =
      (B.tensor D).N (f x ⊗ₜ[k] g y)
    rw [map_N, map_N, N_tensor_tmul]

@[simp] theorem Hom.tensorMap_tmul (f : A.Hom B) (g : C.Hom D) (x : A) (y : C) :
    f.tensorMap g (x ⊗ₜ[k] y) = f x ⊗ₜ[k] g y := rfl

def Equiv.tensorCongr (e : A.Equiv B) (d : C.Equiv D) :
    (A.tensor C).Equiv (B.tensor D) :=
  ⟨e.r.tensorCongr d.r, (e.toHom.tensorMap d.toHom).map_N⟩

@[simp] theorem Equiv.tensorCongr_tmul (e : A.Equiv B) (d : C.Equiv D) (x : A) (y : C) :
    e.tensorCongr d (x ⊗ₜ[k] y) = e x ⊗ₜ[k] d y := rfl

theorem Iso.tensor : A.Iso B → C.Iso D → (A.tensor C).Iso (B.tensor D)
  | ⟨e⟩, ⟨d⟩ => (e.tensorCongr d).iso

end

def equivOfTensor (e : (A.tensor B).r.Equiv C.r)
    (h : ∀ x y, e (A.N x ⊗ₜ[k] y) + e (x ⊗ₜ[k] B.N y) = C.N (e (x ⊗ₜ[k] y))) :
    (A.tensor B).Equiv C :=
  ⟨e, map_N_tensor A B C e.toLinearEquiv.toLinearMap h⟩

/-! ### Structural isomorphisms -/

def tensorComm : (A.tensor B).Equiv (B.tensor A) :=
  equivOfTensor _ _ _ (Representation.TensorProduct.comm A.r.ρ B.r.ρ) fun x y =>
    (add_comm ..).trans (B.N_tensor_tmul A y x).symm

@[simp] theorem tensorComm_tmul (x : A) (y : B) :
    A.tensorComm B (x ⊗ₜ[k] y) = y ⊗ₜ[k] x := rfl

theorem tensor_comm : (A.tensor B).Iso (B.tensor A) := (A.tensorComm B).iso

def tensorOne : (A.tensor 1).Equiv A :=
  equivOfTensor _ _ _ (Representation.TensorProduct.rid k A.r.ρ) fun x a => by
    change (show k from a) • A.N x + (0 : k) • x = A.N ((show k from a) • x)
    rw [zero_smul, add_zero, map_smul]

@[simp] theorem tensorOne_tmul (x : A) (a : k) : A.tensorOne (x ⊗ₜ[k] a) = a • x := rfl

theorem tensor_one : (A.tensor 1).Iso A := A.tensorOne.iso

def oneTensor : ((1 : WD k W).tensor A).Equiv A := (tensorComm ..).trans A.tensorOne

@[simp] theorem oneTensor_tmul (a : k) (x : A) : A.oneTensor (a ⊗ₜ[k] x) = a • x := rfl

theorem one_tensor : ((1 : WD k W).tensor A).Iso A := A.oneTensor.iso

theorem tensor_zero : (A.tensor 0).Iso 0 := by simp

theorem zero_tensor : ((0 : WD k W).tensor A).Iso 0 := by simp

theorem assoc_aux :
    (TensorProduct.assoc k A B C).toLinearMap ∘ₗ ((A.tensor B).tensor C).N =
    (A.tensor (B.tensor C)).N ∘ₗ (TensorProduct.assoc k A B C).toLinearMap := by
  apply TensorProduct.ext_threefold
  intro x y z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, N_tensor_tmul, N_tensor_tmul, N_tensor_tmul, N_tensor_tmul,
    TensorProduct.add_tmul, map_add, map_add, TensorProduct.tmul_add, add_assoc]
  rfl

def tensorAssoc : ((A.tensor B).tensor C).Equiv (A.tensor (B.tensor C)) :=
  ⟨Representation.TensorProduct.assoc A.r.ρ B.r.ρ C.r.ρ,
    DFunLike.congr_fun (assoc_aux A B C)⟩

@[simp] theorem tensorAssoc_tmul (x : A) (y : B) (z : C) :
    A.tensorAssoc B C (x ⊗ₜ[k] y ⊗ₜ[k] z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) := rfl

theorem tensor_assoc : ((A.tensor B).tensor C).Iso (A.tensor (B.tensor C)) :=
  (A.tensorAssoc B C).iso

def tensorProd : (A.tensor (B.prod C)).Equiv ((A.tensor B).prod (A.tensor C)) :=
  let f := ((Hom.id A).tensorMap (B.fst C)).prod ((Hom.id A).tensorMap (B.snd C))
  Equiv.ofBijective f (by
    have he : f.toLinearMap = (TensorProduct.prodRight k k A B C).toLinearMap :=
      TensorProduct.ext' fun _ _ => rfl
    change Function.Bijective f.toLinearMap
    rw [he]
    exact (TensorProduct.prodRight ..).bijective)

@[simp] theorem tensorProd_tmul (x : A) (yz : B.prod C) :
    A.tensorProd B C (x ⊗ₜ[k] yz) = (x ⊗ₜ[k] yz.1, x ⊗ₜ[k] yz.2) := rfl

theorem tensor_prod : (A.tensor (B.prod C)).Iso ((A.tensor B).prod (A.tensor C)) :=
  (A.tensorProd B C).iso

theorem prod_tensor : ((A.prod B).tensor C).Iso ((A.tensor C).prod (B.tensor C)) :=
  (tensor_comm ..).trans ((tensor_prod ..).trans (.prod (tensor_comm ..) (tensor_comm ..)))

variable {ι : Type} [Finite ι] (X : ι → WD k W)

theorem tensorPi_bijective :
    Function.Bijective (Hom.pi fun i => (Hom.id A).tensorMap (proj X i)) := by
  classical
  let := Fintype.ofFinite ι
  let f := Hom.pi fun i => (Hom.id A).tensorMap (proj X i)
  have he : f.toLinearMap = (TensorProduct.piRight k k A (fun i => (X i : Type))).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  change Function.Bijective f.toLinearMap
  rw [he]
  exact (TensorProduct.piRight ..).bijective

def tensorPi : (A.tensor (pi X)).Equiv (pi fun i => A.tensor (X i)) :=
  .ofBijective _ (A.tensorPi_bijective X)

@[simp] theorem tensorPi_tmul (x : A) (y : pi X) (i : ι) :
    A.tensorPi X (x ⊗ₜ[k] y) i = x ⊗ₜ[k] y i := rfl

theorem tensor_pi : (A.tensor (pi X)).Iso (pi fun i => A.tensor (X i)) :=
  (A.tensorPi X).iso

theorem pi_tensor : ((pi X).tensor A).Iso (pi fun i => (X i).tensor A) :=
  (tensor_comm ..).trans ((tensor_pi ..).trans (.pi fun _ => tensor_comm ..))

end OAI.NumberTheory.Langlands.WD
