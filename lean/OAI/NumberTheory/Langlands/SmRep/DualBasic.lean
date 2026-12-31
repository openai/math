module

public import OAI.NumberTheory.Langlands.SmRep.Iso
public import OAI.NumberTheory.Langlands.SmRep.Constructions
public import OAI.NumberTheory.Langlands.SmRep.Fixed

/-!
# Smooth duals and invariant bilinear forms
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable [IsTopologicalGroup G] {π σ τ : SmRep G}

section

variable (π)

lemma dual_ext {l l' : π.dual} (h : ∀ x, π.eval l x = π.eval l' x) : l = l' :=
  π.eval_injective (LinearMap.ext h)

lemma eval_invariant (g : G) (l : π.dual) (x : π) :
    π.eval (π.dual.ρ g l) (π.ρ g x) = π.eval l x := by
  rw [eval_ρ, ρ_inv_ρ]

lemma dual_fixed_iff (S : Set G) (l : π.dual) :
    l ∈ π.dual.fixed S ↔ ∀ g ∈ S, ∀ x, π.eval l (π.ρ g x) = π.eval l x := by
  constructor
  · intro h g hg x
    simpa only [h g hg] using π.eval_invariant g l x
  · intro h g hg
    apply π.dual_ext
    intro x
    obtain ⟨x,rfl⟩ := (π.ρ_bijective g).surjective x
    rw [π.eval_invariant, h g hg]

lemma eval_smooth (l : π.dual) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ x, π.eval l (π.ρ g x) = π.eval l x :=
  (π.dual.smooth l).mono fun g h x => by simpa only [h] using π.eval_invariant g l x

def mkDual (l : π →ₗ[ℂ] ℂ) (h : ∀ᶠ g in 𝓝 (1 : G), ∀ x, l (π.ρ g x) = l x) : π.dual :=
  ⟨l,h.mono fun g hg => LinearMap.ext fun x => by
    change l (π.ρ g⁻¹ x) = l x
    rw [← hg (π.ρ g⁻¹ x), ρ_ρ_inv]⟩

@[simp] lemma eval_mkDual (l : π →ₗ[ℂ] ℂ) (h) : π.eval (π.mkDual l h) = l := rfl

end

namespace Hom

def ofPairing (π σ : SmRep G) (B : π →ₗ[ℂ] σ →ₗ[ℂ] ℂ)
    (hi : ∀ g x y, B (π.ρ g x) (σ.ρ g y) = B x y) : π.Hom σ.dual where
  toFun x := σ.mkDual (B x)
    ((π.smooth x).mono fun g hg y => by simpa only [hg] using hi g x y)
  map_add' x x' := σ.eval_injective (by simp)
  map_smul' a x := σ.eval_injective (by simp)
  comm' g x := by
    apply σ.dual_ext
    intro y
    obtain ⟨y,rfl⟩ := (σ.ρ_bijective g).surjective y
    rw [σ.eval_invariant]
    exact hi g x y

@[simp] lemma eval_ofPairing (π σ : SmRep G) (B : π →ₗ[ℂ] σ →ₗ[ℂ] ℂ) (hi) (x : π) :
    σ.eval (ofPairing π σ B hi x) = B x := rfl

def pairing (f : π.Hom σ.dual) : π →ₗ[ℂ] σ →ₗ[ℂ] ℂ :=
  σ.eval.comp f.toLinearMap

lemma pairing_apply (f : π.Hom σ.dual) (x : π) (y : σ) :
    f.pairing x y = σ.eval (f x) y := rfl

lemma pairing_invariant (f : π.Hom σ.dual) (g : G) (x : π) (y : σ) :
    f.pairing (π.ρ g x) (σ.ρ g y) = f.pairing x y := by
  rw [pairing_apply, f.comm, σ.eval_invariant, pairing_apply]

lemma ext_eval {f g : π.Hom σ.dual} (h : ∀ x y, σ.eval (f x) y = σ.eval (g x) y) :
    f = g :=
  Hom.ext fun x => σ.dual_ext (h x)

def flip (f : π.Hom σ.dual) : σ.Hom π.dual :=
  ofPairing σ π f.pairing.flip fun g y x => f.pairing_invariant g x y

@[simp] lemma eval_flip (f : π.Hom σ.dual) (y : σ) (x : π) :
    π.eval (f.flip y) x = σ.eval (f x) y := rfl

@[simp] lemma flip_flip (f : π.Hom σ.dual) : f.flip.flip = f :=
  ext_eval fun _ _ => rfl

def flipEquiv (π σ : SmRep G) : π.Hom σ.dual ≃ₗ[ℂ] σ.Hom π.dual where
  toFun := flip
  map_add' _ _ := ext_eval (by simp)
  map_smul' _ _ := ext_eval (by simp)
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip

end Hom

def toBidual (π : SmRep G) : π.Hom π.dual.dual :=
  (Hom.id π.dual).flip

@[simp] lemma eval_toBidual (π : SmRep G) (x : π) (l : π.dual) :
    π.dual.eval (π.toBidual x) l = π.eval l x := rfl

namespace Hom

def dual (f : π.Hom σ) : σ.dual.Hom π.dual :=
  (σ.toBidual.comp f).flip

@[simp] lemma eval_dual (f : π.Hom σ) (l : σ.dual) (x : π) :
    π.eval (f.dual l) x = σ.eval l (f x) := rfl

@[simp] lemma dual_id (π : SmRep G) : (id π).dual = id π.dual :=
  ext_eval fun _ _ => rfl

lemma dual_comp (g : σ.Hom τ) (f : π.Hom σ) :
    (g.comp f).dual = f.dual.comp g.dual :=
  ext_eval fun _ _ => rfl

lemma dual_dual_toBidual (f : π.Hom σ) (x : π) :
    f.dual.dual (π.toBidual x) = σ.toBidual (f x) :=
  σ.dual.dual_ext fun _ => rfl

@[simp] lemma dual_toBidual (π : SmRep G) (l : π.dual) :
    π.toBidual.dual (π.dual.toBidual l) = l :=
  π.dual_ext fun _ => rfl

def dualLinear (π σ : SmRep G) : π.Hom σ →ₗ[ℂ] σ.dual.Hom π.dual where
  toFun := dual
  map_add' _ _ := ext_eval (by simp)
  map_smul' _ _ := ext_eval (by simp)

lemma dual_injective_of_surjective (f : π.Hom σ) (hf : Function.Surjective f) :
    Function.Injective f.dual := by
  intro l l' he
  apply σ.dual_ext
  intro x
  obtain ⟨x,rfl⟩ := hf x
  rw [← eval_dual, ← eval_dual, he]

end Hom

def Iso.dual (e : π.Iso σ) : σ.dual.Iso π.dual :=
  e.toHom.dual.ofInverse e.symm.toHom.dual
    (fun _ => σ.dual_ext (by simp)) (fun _ => π.dual_ext (by simp))

@[simp] lemma Iso.eval_dual (e : π.Iso σ) (l : σ.dual) (x : π) :
    π.eval (e.dual l) x = σ.eval l (e x) := rfl

lemma IsIso.dual (e : π.IsIso σ) : π.dual.IsIso σ.dual :=
  e.some.dual.symm.isIso

lemma subsingleton_dual (h : Subsingleton π) : Subsingleton π.dual := by
  constructor; intro _ _
  apply π.dual_ext
  intro x; rw [h.elim x 0, map_zero, map_zero]

end OAI.NumberTheory.Langlands.SmRep
