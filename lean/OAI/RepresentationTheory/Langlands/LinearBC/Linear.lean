module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Naturality calculations for extension of scalars

Linear algebra used to record compatibility with both representation
operations and Weil–Deligne monodromy operators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.RepresentationTheory.Langlands.LinearBC

open TensorProduct

variable {k l : Type*} [Field k] [Field l] [Algebra k l]
  {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]

variable (l) {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W']
  [Module k V'] [Module k W']

theorem prod_natural (f : V →ₗ[k] V') (g : W →ₗ[k] W') :
    prodRight k l l V' W' ∘ₗ (f.prodMap g).baseChange l =
      (f.baseChange l).prodMap (g.baseChange l) ∘ₗ prodRight k l l V W := by
  apply (isBaseChange ..).algHom_ext
  intro x
  simp

section Pi

variable {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)]

variable (k) in
/-- Canonical equivalence distributing extension over finite products. -/
def piEquiv : l ⊗[k] (∀ i, M i) ≃ₗ[l] ∀ i, l ⊗[k] M i :=
  letI := Fintype.ofFinite ι
  letI := Classical.typeDecidableEq ι
  piRight k l l M

variable {M}

theorem piEquiv_tmul (c : l) (m : ∀ i, M i) :
    piEquiv k l M (c ⊗ₜ[k] m) = fun i => c ⊗ₜ[k] m i := by
  simp [piEquiv]

theorem pi_natural {N : ι → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module k (N i)] (f : ∀ i, M i →ₗ[k] N i) :
    piEquiv k l N ∘ₗ (LinearMap.piMap f).baseChange l =
      LinearMap.piMap (fun i => (f i).baseChange l) ∘ₗ piEquiv k l M := by
  apply (isBaseChange ..).algHom_ext
  intro x
  funext i
  simp [piEquiv_tmul]

end Pi

open AlgebraTensorModule in
theorem tensor_natural (f : V →ₗ[k] V') (g : W →ₗ[k] W') :
    distribBaseChange k l V' W' ∘ₗ (TensorProduct.map f g).baseChange l =
      TensorProduct.map (f.baseChange l) (g.baseChange l) ∘ₗ distribBaseChange k l V W := by
  ext
  simp

variable [Module.Finite k V]

section Dual

open Module Dual

variable (k V) in
/-- Duality and scalar extension. -/
def dualEquiv : l ⊗[k] Dual k V ≃ₗ[l] Dual l (l ⊗[k] V) :=
  (isBaseChange ..).toDualBaseChange

theorem dualEquiv_apply (c : l) (f : Dual k V) (x : V) :
    dualEquiv k l V (c ⊗ₜ[k] f) (1 ⊗ₜ[k] x) = c * algebraMap k l (f x) :=
  (isBaseChange ..).toDualBaseChange_tmul c f x

theorem dual_natural [Module.Finite k V'] (f : V →ₗ[k] V') :
    dualEquiv k l V ∘ₗ (transpose f).baseChange l =
      transpose (f.baseChange l) ∘ₗ dualEquiv k l V' := by
  apply (isBaseChange ..).algHom_ext
  intro x
  apply (isBaseChange ..).algHom_ext
  intro y
  simp [Dual.transpose_apply, dualEquiv_apply]

end Dual

section Hom

variable (k V W) in
theorem isBaseChange_hom : IsBaseChange l (LinearMap.baseChangeHom k l V W) := by
  have e : LinearMap.baseChangeHom k l V W =
      (isBaseChange ..).linearMapLeftRightHom (mk k l W 1) := by
    apply LinearMap.ext
    intro f
    apply (isBaseChange ..).algHom_ext
    intro x
    rw [IsBaseChange.linearMapLeftRightHom_comp_apply]
    rfl
  rw [e]
  exact (isBaseChange ..).linearMapLeftRight (isBaseChange ..)

variable (k V W) in
/-- Internal Hom and scalar extension. -/
def homEquiv :
    l ⊗[k] (V →ₗ[k] W) ≃ₗ[l] (l ⊗[k] V →ₗ[l] l ⊗[k] W) :=
  (isBaseChange_hom ..).equiv

theorem homEquiv_tmul (c : l) (f : V →ₗ[k] W) :
    homEquiv k l V W (c ⊗ₜ[k] f) = c • f.baseChange l :=
  (isBaseChange_hom ..).equiv_tmul c f

end Hom

end OAI.RepresentationTheory.Langlands.LinearBC
