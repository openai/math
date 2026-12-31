module

public import OAI.NumberTheory.Langlands.SmRep.TensorBasic

/-!
# Tensor isomorphisms
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped TensorProduct

section

variable (π σ τ : SmRep G)

lemma pull_tensor (f : H →ₜ* G) :
    (π.tensor σ).pull f = (π.pull f).tensor (σ.pull f) := rfl

def tensorComm : (π.tensor σ).Iso (σ.tensor π) :=
  ⟨TensorProduct.comm ℂ π σ, by
    intro g t
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      rw [tensor_ρ_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul, tensor_ρ_tmul]
    | add a b ha hb => simp [ha,hb]⟩

@[simp] lemma tensorComm_tmul (x : π) (y : σ) :
    π.tensorComm σ (x ⊗ₜ[ℂ] y) = y ⊗ₜ[ℂ] x :=
  TensorProduct.comm_tmul ..

def tensorAssoc : ((π.tensor σ).tensor τ).Iso (π.tensor (σ.tensor τ)) :=
  ⟨TensorProduct.assoc ℂ π σ τ, by
    intro g t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp [ha,hb]
    | tmul s z =>
      induction s using TensorProduct.inductionOn with
      | add a b ha hb => simp [TensorProduct.add_tmul,ha,hb]
      | tmul x y =>
        rw [tensor_ρ_tmul, tensor_ρ_tmul, TensorProduct.assoc_tmul,
          TensorProduct.assoc_tmul, tensor_ρ_tmul, tensor_ρ_tmul]⟩

@[simp] lemma tensorAssoc_tmul (x : π) (y : σ) (z : τ) :
    π.tensorAssoc σ τ ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z) :=
  TensorProduct.assoc_tmul ..

lemma trivial_ρ {V : Type} [AddCommGroup V] [Module ℂ V] (g : G) (x : V) :
    (trivial G V).ρ g x = x := rfl

def tensorLid : ((trivial G ℂ).tensor π).Iso π :=
  ⟨TensorProduct.lid ℂ π, by
    intro g t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp [ha,hb]
    | tmul c x =>
      rw [tensor_ρ_tmul,trivial_ρ,TensorProduct.lid_tmul,TensorProduct.lid_tmul,map_smul]⟩

@[simp] lemma tensorLid_tmul (c : ℂ) (x : π) :
    π.tensorLid (c ⊗ₜ[ℂ] x) = c • x :=
  TensorProduct.lid_tmul ..

def tensorRid : (π.tensor (trivial G ℂ)).Iso π :=
  (π.tensorComm _).trans π.tensorLid

@[simp] lemma tensorRid_tmul (x : π) (c : ℂ) :
    π.tensorRid (x ⊗ₜ[ℂ] c) = c • x := by simp [tensorRid]

end

variable (π : SmRep G) (σ : SmRep H)
variable {J : Type} [Group J] [TopologicalSpace J]

lemma pull_outer (f : J →ₜ* G × H) :
    (π.outer σ).pull f =
      (π.pull ((ContinuousMonoidHom.fst G H).comp f)).tensor
      (σ.pull ((ContinuousMonoidHom.snd G H).comp f)) := rfl

lemma pull_outer_prod (f : J →ₜ* G) (g : J →ₜ* H) :
    (π.outer σ).pull (f.prod g) = (π.pull f).tensor (σ.pull g) := rfl

lemma pull_outer_prodMap {L : Type} [Group L] [TopologicalSpace L]
    (f : J →ₜ* G) (g : L →ₜ* H) :
    (π.outer σ).pull (f.prodMap g) = (π.pull f).outer (σ.pull g) := rfl

def swap (G H : Type) [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] :
    G × H →ₜ* H × G :=
  (ContinuousMonoidHom.snd G H).prod (.fst G H)

@[simp] lemma swap_apply (g : G × H) : swap G H g = (g.2,g.1) := rfl

lemma surjective_swap : Function.Surjective (swap G H) := fun g => ⟨(g.2,g.1),rfl⟩

def outerComm : (π.outer σ).Iso ((σ.outer π).pull (swap G H)) :=
  tensorComm (π.pull (.fst G H)) (σ.pull (.snd G H))

@[simp] lemma outerComm_tmul (x : π) (y : σ) :
    π.outerComm σ (x ⊗ₜ[ℂ] y) = y ⊗ₜ[ℂ] x :=
  TensorProduct.comm_tmul ..

def outerInl (y : σ) : π.Hom ((π.outer σ).pull (.inl G H)) :=
  ⟨(TensorProduct.mk ℂ π σ).flip y, fun g x => by
    change π.ρ g x ⊗ₜ[ℂ] y = (π.outer σ).ρ (g,1) (x ⊗ₜ[ℂ] y)
    simp [outer_ρ_tmul]⟩

def outerInr (x : π) : σ.Hom ((π.outer σ).pull (.inr G H)) :=
  ⟨TensorProduct.mk ℂ π σ x, fun g y => by
    change x ⊗ₜ[ℂ] σ.ρ g y = (π.outer σ).ρ (1,g) (x ⊗ₜ[ℂ] y)
    simp [outer_ρ_tmul]⟩

@[simp] lemma outerInl_apply (y : σ) (x : π) : π.outerInl σ y x = x ⊗ₜ[ℂ] y := rfl
@[simp] lemma outerInr_apply (x : π) (y : σ) : π.outerInr σ x y = x ⊗ₜ[ℂ] y := rfl

lemma outerInl_injective {y : σ} (hy : y ≠ 0) : Function.Injective (π.outerInl σ y) :=
  (injective_iff_map_eq_zero _).mpr fun _ h => by_contradiction fun ne => tmul_ne_zero ne hy h

lemma outerInr_injective {x : π} (hx : x ≠ 0) : Function.Injective (π.outerInr σ x) :=
  (injective_iff_map_eq_zero _).mpr fun _ h => by_contradiction fun ne => tmul_ne_zero hx ne h

end OAI.NumberTheory.Langlands.SmRep
