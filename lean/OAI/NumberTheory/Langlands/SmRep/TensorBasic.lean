module

public import OAI.NumberTheory.Langlands.SmRep.Pull
public import OAI.NumberTheory.Langlands.SmRep.ExactOp
import Mathlib.RingTheory.Flat.Basic

/-!
# Tensor products and exactness
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped TensorProduct

section

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]

variable (W) in
def contractLeft (f : V →ₗ[ℂ] ℂ) : V ⊗[ℂ] W →ₗ[ℂ] W :=
  (TensorProduct.lid ℂ W).toLinearMap.comp (f.rTensor W)

variable (V) in
def contractRight (f : W →ₗ[ℂ] ℂ) : V ⊗[ℂ] W →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap.comp (f.lTensor V)

@[simp] lemma contractLeft_tmul (f : V →ₗ[ℂ] ℂ) (x : V) (y : W) :
    contractLeft W f (x ⊗ₜ[ℂ] y) = f x • y := by simp [contractLeft]

@[simp] lemma contractRight_tmul (f : W →ₗ[ℂ] ℂ) (x : V) (y : W) :
    contractRight V f (x ⊗ₜ[ℂ] y) = f y • x := by simp [contractRight]

lemma tmul_ne_zero {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[ℂ] y ≠ 0 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  intro he
  exact hy (by simpa [hl] using congrArg (contractLeft W l) he)

lemma nontrivial_tensorProduct :
    Nontrivial (V ⊗[ℂ] W) ↔ Nontrivial V ∧ Nontrivial W := by
  constructor
  · intro h
    constructor <;> rw [← not_subsingleton_iff_nontrivial] <;> intro
      <;> exact not_subsingleton (V ⊗[ℂ] W) inferInstance
  · rintro ⟨_,_⟩
    obtain ⟨_,hx⟩ := exists_ne (0 : V)
    obtain ⟨_,hy⟩ := exists_ne (0 : W)
    exact ⟨_,_,tmul_ne_zero hx hy⟩

end

variable {π σ τ ν : SmRep G}

lemma nontrivial_tensor (π σ : SmRep G) :
    Nontrivial (π.tensor σ) ↔ Nontrivial π ∧ Nontrivial σ :=
  nontrivial_tensorProduct

lemma nontrivial_outer (π : SmRep G) (σ : SmRep H) :
    Nontrivial (π.outer σ) ↔ Nontrivial π ∧ Nontrivial σ :=
  nontrivial_tensorProduct

namespace Hom

def tensorLift (π σ τ : SmRep G) (B : π →ₗ[ℂ] σ →ₗ[ℂ] τ)
    (h : ∀ g x y, B (π.ρ g x) (σ.ρ g y) = τ.ρ g (B x y)) :
    (π.tensor σ).Hom τ :=
  ⟨TensorProduct.lift B, by
    intro g z
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [tensor_ρ_tmul]; exact h g x y
    | add a b ha hb => simp [ha,hb]⟩

@[simp] lemma tensorLift_tmul (π σ τ : SmRep G) (B : π →ₗ[ℂ] σ →ₗ[ℂ] τ) (h)
    (x : π) (y : σ) : tensorLift π σ τ B h (x ⊗ₜ[ℂ] y) = B x y :=
  TensorProduct.lift.tmul ..

def tensor (f : π.Hom σ) (g : τ.Hom ν) : (π.tensor τ).Hom (σ.tensor ν) :=
  ⟨TensorProduct.map f.toLinearMap g.toLinearMap, by
    intro k z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [tensor_ρ_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, tensor_ρ_tmul]
      rw [f.comm', g.comm']
    | add a b ha hb => simp [ha,hb]⟩

@[simp] lemma tensor_tmul (f : π.Hom σ) (g : τ.Hom ν) (x : π) (y : τ) :
    f.tensor g (x ⊗ₜ[ℂ] y) = f x ⊗ₜ[ℂ] g y :=
  TensorProduct.map_tmul f.toLinearMap g.toLinearMap x y

lemma tensor_injective {f : π.Hom σ} {g : τ.Hom ν} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (f.tensor g) :=
  TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap hf hg

lemma tensor_surjective {f : π.Hom σ} {g : τ.Hom ν} (hf : Function.Surjective f)
    (hg : Function.Surjective g) : Function.Surjective (f.tensor g) :=
  TensorProduct.map_surjective (g := f.toLinearMap) (g' := g.toLinearMap) hf hg

end Hom

def Iso.tensor (e : π.Iso σ) (d : τ.Iso ν) : (π.tensor τ).Iso (σ.tensor ν) :=
  ⟨TensorProduct.congr e.toLinearEquiv d.toLinearEquiv, (e.toHom.tensor d.toHom).comm⟩

@[simp] lemma Iso.tensor_tmul (e : π.Iso σ) (d : τ.Iso ν) (x : π) (y : τ) :
    e.tensor d (x ⊗ₜ[ℂ] y) = e x ⊗ₜ[ℂ] d y :=
  e.toHom.tensor_tmul d.toHom x y

lemma IsIso.tensor (e : π.IsIso σ) (d : τ.IsIso ν) : (π.tensor τ).IsIso (σ.tensor ν) :=
  (e.some.tensor d.some).isIso

lemma SES.tensor_right {f : π.Hom σ} {g : σ.Hom τ} (h : SES f g) (ν : SmRep G) :
    SES (f.tensor (.id ν)) (g.tensor (.id ν)) where
  injective := Hom.tensor_injective h.injective (fun _ _ h => h)
  surjective := Hom.tensor_surjective h.surjective (fun x => ⟨x,rfl⟩)
  exact := rTensor_exact ν (f := f.toLinearMap) (g := g.toLinearMap) h.exact h.surjective

lemma SES.tensor_left {f : π.Hom σ} {g : σ.Hom τ} (h : SES f g) (ν : SmRep G) :
    SES ((Hom.id ν).tensor f) ((Hom.id ν).tensor g) where
  injective := Hom.tensor_injective (fun _ _ h => h) h.injective
  surjective := Hom.tensor_surjective (fun x => ⟨x,rfl⟩) h.surjective
  exact := lTensor_exact ν (f := f.toLinearMap) (g := g.toLinearMap) h.exact h.surjective

lemma exactOp_tensor_right (ν : SmRep G) : ExactOp (fun π => π.tensor ν) where
  zero {π} _ := inferInstanceAs (Subsingleton (π.V ⊗[ℂ] ν.V))
  ses h := .inl (h.tensor_right ν).extension

lemma exactOp_tensor_left (ν : SmRep G) : ExactOp (fun π => ν.tensor π) where
  zero {π} _ := inferInstanceAs (Subsingleton (ν.V ⊗[ℂ] π.V))
  ses h := .inl (h.tensor_left ν).extension

variable {a b : SmRep H}

def Hom.outer (f : π.Hom σ) (g : a.Hom b) : (π.outer a).Hom (σ.outer b) :=
  (f.pull (.fst G H)).tensor (g.pull (.snd G H))

@[simp] lemma Hom.outer_tmul (f : π.Hom σ) (g : a.Hom b) (x : π) (y : a) :
    f.outer g (x ⊗ₜ[ℂ] y) = f x ⊗ₜ[ℂ] g y :=
  (f.pull (.fst G H)).tensor_tmul (g.pull (.snd G H)) x y

lemma Hom.outer_injective {f : π.Hom σ} {g : a.Hom b} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (f.outer g) :=
  tensor_injective (f := f.pull (.fst G H)) (g := g.pull (.snd G H)) hf hg

lemma Hom.outer_surjective {f : π.Hom σ} {g : a.Hom b} (hf : Function.Surjective f)
    (hg : Function.Surjective g) : Function.Surjective (f.outer g) :=
  tensor_surjective (f := f.pull (.fst G H)) (g := g.pull (.snd G H)) hf hg

def Iso.outer (e : π.Iso σ) (d : a.Iso b) : (π.outer a).Iso (σ.outer b) :=
  (e.pull (.fst G H)).tensor (d.pull (.snd G H))

@[simp] lemma Iso.outer_tmul (e : π.Iso σ) (d : a.Iso b) (x : π) (y : a) :
    e.outer d (x ⊗ₜ[ℂ] y) = e x ⊗ₜ[ℂ] d y :=
  e.toHom.outer_tmul d.toHom x y

lemma IsIso.outer (e : π.IsIso σ) (d : a.IsIso b) : (π.outer a).IsIso (σ.outer b) :=
  (e.some.outer d.some).isIso

lemma SES.outer_right {f : π.Hom σ} {g : σ.Hom τ} (h : SES f g) (a : SmRep H) :
    SES (f.outer (.id a)) (g.outer (.id a)) :=
  (h.pull (.fst G H)).tensor_right _

lemma SES.outer_left {f : π.Hom σ} {g : σ.Hom τ} (h : SES f g) (a : SmRep H) :
    SES ((Hom.id a).outer f) ((Hom.id a).outer g) :=
  (h.pull (.snd H G)).tensor_left _

variable (G)

lemma exactOp_outer_right (a : SmRep H) : ExactOp (fun π : SmRep G => π.outer a) where
  zero {π} _ := inferInstanceAs (Subsingleton (π.V ⊗[ℂ] a.V))
  ses h := .inl (h.outer_right a).extension

lemma exactOp_outer_left (a : SmRep H) : ExactOp (fun π : SmRep G => a.outer π) where
  zero {π} _ := inferInstanceAs (Subsingleton (a.V ⊗[ℂ] π.V))
  ses h := .inl (h.outer_left a).extension

end OAI.NumberTheory.Langlands.SmRep
