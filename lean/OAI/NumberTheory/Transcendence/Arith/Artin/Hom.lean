module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Basic

/-!
# Artin equivariant Hom API

A few constructions not already directly supplied by
`Representation.IntertwiningMap`, and wrappers for convenience.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

section
variable {A B C}

variable (A) in
/-- Postcomposition. -/
abbrev post :
    B.Hom C →ₗ[k] A.Hom B →ₗ[k] A.Hom C :=
  IntertwiningMap.llcomp A.ρ B.ρ C.ρ

theorem post_apply (g : B.Hom C) (f : A.Hom B) :
    post A g f = g.comp f := rfl

variable (C) in
/-- Precomposition. -/
abbrev pre :
    A.Hom B →ₗ[k] B.Hom C →ₗ[k] A.Hom C :=
  (post (B := B) (C := C) A).flip

theorem pre_apply (f : A.Hom B) (g : B.Hom C) :
    pre C f g = g.comp f := rfl

variable (A) in
def postIso (e : B.Iso C) :
    A.Hom B ≃ₗ[k] A.Hom C :=
  LinearEquiv.ofLinearMap (post A e.toIntertwiningMap) (post A e.symm.toIntertwiningMap)
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => e.apply_symm_apply (f v))
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => e.symm_apply_apply (f v))

theorem postIso_apply (e : B.Iso C) (f : A.Hom B) :
    postIso A e f = e.toIntertwiningMap.comp f := rfl


variable (C) in
def preIso (e : A.Iso B) :
    B.Hom C ≃ₗ[k] A.Hom C :=
  LinearEquiv.ofLinearMap (pre C e.toIntertwiningMap) (pre C e.symm.toIntertwiningMap)
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => congrArg f (e.symm_apply_apply v))
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => congrArg f (e.apply_symm_apply v))

theorem preIso_apply (e : A.Iso B) (f : B.Hom C) :
    preIso C e f = f.comp e.toIntertwiningMap := rfl

theorem pair_iso_left (C : Artin k G) (e : A.Iso B) : A.pair C = B.pair C :=
  (preIso C e).finrank_eq.symm

theorem pair_iso_right (C : Artin k G) (e : A.Iso B) : C.pair A = C.pair B :=
  (postIso C e).finrank_eq

theorem mult_iso (e : A.Iso B) : A.mult = B.mult :=
  funext fun _ => pair_iso_right _ e

theorem post_injective (A : Artin k G) {f : B.Hom C} (hf : Function.Injective f) :
    Function.Injective (post A f) :=
  fun _ _ h => DFunLike.ext _ _ fun v => hf (DFunLike.congr_fun h v)

theorem pre_injective (C : Artin k G) {f : A.Hom B} (hf : Function.Surjective f) :
    Function.Injective (pre C f) :=
  fun _ _ h => DFunLike.ext _ _ <| hf.forall.mpr fun v => DFunLike.congr_fun h v


theorem pair_le_post (A : Artin k G) (f : B.Hom C) (hf : Function.Injective f) :
    A.pair B ≤ A.pair C :=
  LinearMap.finrank_le_finrank_of_injective (post_injective A hf)

theorem pair_le_pre (C : Artin k G) (f : A.Hom B) (hf : Function.Surjective f) :
    B.pair C ≤ A.pair C :=
  LinearMap.finrank_le_finrank_of_injective (pre_injective C hf)

theorem mult_le_of_injective (f : A.Hom B) (hf : Function.Injective f) (i : Irr k G) :
    A.mult i ≤ B.mult i :=
  pair_le_post _ f hf

theorem dim_le_of_injective (f : A.Hom B) (hf : Function.Injective f) :
    A.dim ≤ B.dim :=
  LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf

theorem ker_le_of_injective (f : A.Hom B) (hf : Function.Injective f) :
    B.ρ.ker ≤ A.ρ.ker := by
  intro g hg
  change B.ρ g = 1 at hg
  exact LinearMap.ext fun v => hf (by rw [f.map_rho, hg]; rfl)

theorem ker_iso (e : A.Iso B) : A.ρ.ker = B.ρ.ker :=
  le_antisymm
    (ker_le_of_injective e.symm.toIntertwiningMap (EquivLike.injective e.symm))
    (ker_le_of_injective e.toIntertwiningMap (EquivLike.injective e))

end

variable [IsTopologicalGroup G]


lemma prod_rho (g : G) :
    (A.prod B).ρ g = (A.ρ g).prodMap (B.ρ g) := rfl

lemma prod_rho_apply (g : G) (x : A.V × B.V) :
    (A.prod B).ρ g x = (A.ρ g x.1, B.ρ g x.2) := rfl

def fst : (A.prod B).Hom A := IntertwiningMap.fst k A.ρ B.ρ
def snd : (A.prod B).Hom B := IntertwiningMap.snd k A.ρ B.ρ
def inl : A.Hom (A.prod B) := IntertwiningMap.inl k A.ρ B.ρ
def inr : B.Hom (A.prod B) := IntertwiningMap.inr k A.ρ B.ρ

@[simp] theorem fst_apply (x : (A.prod B).V) : A.fst B x = x.1 := rfl
@[simp] theorem snd_apply (x : (A.prod B).V) : A.snd B x = x.2 := rfl
@[simp] theorem inl_apply (x : A.V) : A.inl B x = (x,0) := rfl
@[simp] theorem inr_apply (x : B.V) : A.inr B x = (0,x) := rfl

theorem inl_injective : Function.Injective (A.inl B) :=
  Function.LeftInverse.injective (g := A.fst B) (fun _ => rfl)
theorem inr_injective : Function.Injective (A.inr B) :=
  Function.LeftInverse.injective (g := A.snd B) (fun _ => rfl)
theorem inl_add_inr (x : A.V) (y : B.V) :
    A.inl B x + A.inr B y = (x,y) :=
  Prod.ext (add_zero x) (zero_add y)


def homProdRight : A.Hom (B.prod C) ≃ₗ[k] A.Hom B × A.Hom C where
  __ := (post A (fst B C)).prod (post A (snd B C))
  invFun p := p.1.prod p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem homProdRight_apply (f : A.Hom (B.prod C)) :
    A.homProdRight B C f = ((fst B C).comp f, (snd B C).comp f) := rfl

variable {A B C} in
def Hom.coprod (f : A.Hom C) (g : B.Hom C) : (A.prod B).Hom C :=
  f.comp (fst A B) + g.comp (snd A B)

variable {A B C} in
@[simp] theorem Hom.coprod_apply (f : A.Hom C) (g : B.Hom C) (x : (A.prod B).V) :
    f.coprod g x = f x.1 + g x.2 := rfl

def homProdLeft : (A.prod B).Hom C ≃ₗ[k] A.Hom C × B.Hom C where
  __ := (pre C (inl A B)).prod (pre C (inr A B))
  invFun p := p.1.coprod p.2
  left_inv f := DFunLike.ext _ _ fun x => by
    change f (inl A B x.1) + f (inr A B x.2) = f x
    rw [← map_add, inl_add_inr]
    rfl
  right_inv p := Prod.ext
    (DFunLike.ext _ _ fun x => show p.1 x + p.2 0 = p.1 x by simp)
    (DFunLike.ext _ _ fun x => show p.1 0 + p.2 x = p.2 x by simp)


theorem homProdLeft_apply (f : (A.prod B).Hom C) :
    A.homProdLeft B C f = (f.comp (inl A B), f.comp (inr A B)) := rfl

@[simp] theorem pair_prod_left :
    (A.prod B).pair C = A.pair C + B.pair C :=
  (homProdLeft A B C).finrank_eq.trans Module.finrank_prod

@[simp] theorem pair_prod_right :
    A.pair (B.prod C) = A.pair B + A.pair C :=
  (homProdRight A B C).finrank_eq.trans Module.finrank_prod

@[simp] theorem mult_prod (i : Irr k G) :
    (A.prod B).mult i = A.mult i + B.mult i :=
  pair_prod_right _ A B

@[simp] theorem ker_prod :
    (A.prod B).ρ.ker = A.ρ.ker ⊓ B.ρ.ker := by
  apply le_antisymm
  · exact le_inf (ker_le_of_injective _ (inl_injective A B))
      (ker_le_of_injective _ (inr_injective A B))
  · intro g hg
    rcases hg with ⟨ha,hb⟩
    change A.ρ g = 1 at ha
    change B.ρ g = 1 at hb
    change (A.prod B).ρ g = 1
    rw [prod_rho,ha,hb]
    rfl

variable {A B C} in
def prodIso {D : Artin k G} (e : A.Iso C) (f : B.Iso D) :
    (A.prod B).Iso (C.prod D) :=
  Representation.Equiv.mk (e.toLinearEquiv.prodCongr f.toLinearEquiv)
    fun g => LinearMap.ext fun x => Prod.ext (e.map_rho g x.1) (f.map_rho g x.2)

end Artin

end OAI.NumberTheory.Transcendence
