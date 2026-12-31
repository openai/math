module

public import OAI.NumberTheory.Langlands.SmRep.Defs
public import Mathlib.Algebra.Module.TransferInstance

/-!
# Algebra of intertwining maps
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}

namespace Hom

def carrier (π σ : SmRep G) : Submodule ℂ (π →ₗ[ℂ] σ) where
  carrier := {f | ∀ g x, f (π.ρ g x) = σ.ρ g (f x)}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh g x
    simp [hf g, hh g]
  smul_mem' := by
    intro c f hf g x
    simp [hf g]

def equivCarrier : (π.Hom σ) ≃ carrier π σ where
  toFun f := ⟨f.toLinearMap, f.comm'⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (π.Hom σ) := fast_instance% equivCarrier.addCommGroup
instance : Module ℂ (π.Hom σ) := fast_instance% equivCarrier.addEquiv.module ℂ

@[simp] lemma zero_apply (x : π) : (0 : π.Hom σ) x = 0 := rfl

@[simp] lemma add_apply (f g : π.Hom σ) (x : π) : (f + g) x = f x + g x := rfl

@[simp] lemma sub_apply (f g : π.Hom σ) (x : π) : (f - g) x = f x - g x := rfl

@[simp] lemma neg_apply (f : π.Hom σ) (x : π) : (-f) x = -f x := rfl

@[simp] lemma smul_apply (c : ℂ) (f : π.Hom σ) (x : π) : (c • f) x = c • f x := rfl

def app (x : π) : π.Hom σ →ₗ[ℂ] σ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → π.Hom σ) (x : π) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (app x) f s

def forget (π σ : SmRep G) : π.Hom σ →ₗ[ℂ] (π →ₗ[ℂ] σ) where
  toFun := toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma id_comp (f : π.Hom σ) : (id σ).comp f = f := rfl
@[simp] lemma comp_id (f : π.Hom σ) : f.comp (id π) = f := rfl

lemma comp_assoc (f : τ.Hom ν) (g : σ.Hom τ) (h : π.Hom σ) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

@[simp] lemma zero_comp (f : π.Hom σ) : (0 : σ.Hom τ).comp f = 0 := by ext; simp
@[simp] lemma comp_zero (f : σ.Hom τ) : f.comp (0 : π.Hom σ) = 0 := by ext; simp

lemma add_comp (f f' : σ.Hom τ) (g : π.Hom σ) :
    (f + f').comp g = f.comp g + f'.comp g := by ext; simp

lemma smul_comp (c : ℂ) (f : σ.Hom τ) (g : π.Hom σ) :
    (c • f).comp g = c • f.comp g := by ext; simp

lemma comp_add (f : σ.Hom τ) (g g' : π.Hom σ) :
    f.comp (g + g') = f.comp g + f.comp g' := by ext; simp

lemma comp_smul (f : σ.Hom τ) (c : ℂ) (g : π.Hom σ) :
    f.comp (c • g) = c • f.comp g := by ext; simp

def llcomp (π σ τ : SmRep G) : σ.Hom τ →ₗ[ℂ] π.Hom σ →ₗ[ℂ] π.Hom τ where
  toFun f := { toFun := f.comp, map_add' := comp_add _, map_smul' := comp_smul _ }
  map_add' f g := LinearMap.ext fun _ => add_comp f g _
  map_smul' c f := LinearMap.ext fun _ => smul_comp c f _

@[simp]
lemma llcomp_apply (f : σ.Hom τ) (g : π.Hom σ) :
    llcomp π σ τ f g = f.comp g := rfl

@[simp] lemma ofBijective_toHom (f : π.Hom σ) (hf : Function.Bijective f) :
    (f.ofBijective hf).toHom = f := rfl

@[simp] lemma ofBijective_apply (f : π.Hom σ) (hf : Function.Bijective f) (x : π) :
    f.ofBijective hf x = f x := rfl

end Hom

namespace Iso

/-- Transport an intertwining map across isomorphisms of source and target. -/
def homCongr (e : π.Iso σ) (d : τ.Iso ν) : π.Hom τ ≃ₗ[ℂ] σ.Hom ν where
  toFun f := d.toHom.comp (f.comp e.symm.toHom)
  invFun g := d.symm.toHom.comp (g.comp e.toHom)
  left_inv f := by ext; simp
  right_inv f := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
lemma homCongr_apply (e : π.Iso σ) (d : τ.Iso ν) (f : π.Hom τ) (x : σ) :
    e.homCongr d f x = d (f (e.symm x)) := rfl

end Iso
end OAI.NumberTheory.Langlands.SmRep
