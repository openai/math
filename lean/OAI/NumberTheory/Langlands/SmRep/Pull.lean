module

public import OAI.NumberTheory.Langlands.SmRep.Irred

/-!
# Pulling back smooth representations
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}
variable {J : Type} [Group J] [TopologicalSpace J]

section

variable (f : H →ₜ* G)

def Hom.pull (T : π.Hom σ) : (π.pull f).Hom (σ.pull f) :=
  ⟨T.toLinearMap,fun h => T.comm (f h)⟩

lemma Hom.pull_apply (T : π.Hom σ) (x : π) : T.pull f x = T x := rfl

lemma Hom.pull_injective : Function.Injective (fun T : π.Hom σ => T.pull f) :=
  fun _ _ e => by
    have h := DFunLike.congr_fun e
    exact Hom.ext h

def Iso.pull (e : π.Iso σ) : (π.pull f).Iso (σ.pull f) :=
  ⟨e.toLinearEquiv,fun h => e.comm (f h)⟩

lemma Iso.pull_apply (e : π.Iso σ) (x : π) : e.pull f x = e x := rfl

lemma IsIso.pull (e : π.IsIso σ) : (π.pull f).IsIso (σ.pull f) :=
  (e.some.pull f).isIso

lemma SES.pull {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p) :
    SES (i.pull f) (p.pull f) :=
  ⟨h.injective,h.exact,h.surjective⟩

def Sub.pull (S : π.Sub) : (π.pull f).Sub :=
  ⟨S.toSubmodule, fun h => S.stable (f h)⟩

lemma Sub.pull_injective : Function.Injective (fun S : π.Sub => S.pull f) :=
  fun _ _ e => by
    have h := congrArg Sub.toSubmodule e
    exact toSubmodule_injective h

lemma Irred.of_pull (h : (π.pull f).Irred) : π.Irred := by
  refine π.irred_iff.mpr ⟨h.nontrivial, fun S => ?_⟩
  rcases h.eq_bot_or_eq_top (S.pull f) with he | he
  · exact .inl (Sub.pull_injective f he)
  · exact .inr (Sub.pull_injective f he)

end

lemma pull_id (π : SmRep G) : π.pull (.id G) = π := rfl

lemma pull_comp (π : SmRep G) (f : H →ₜ* G) (g : J →ₜ* H) :
    π.pull (f.comp g) = (π.pull f).pull g := rfl

def pull_inner (π : SmRep G) (f g : H →ₜ* G) (a : G)
    (h : ∀ x, a * f x = g x * a) : (π.pull f).Iso (π.pull g) where
  toLinearEquiv := LinearEquiv.ofLinearMap (π.ρ a) (π.ρ a⁻¹)
    (by ext; change π.ρ _ (π.ρ _ _) = _; rw [← ρ_mul, mul_inv_cancel, ρ_one]; rfl)
    (by ext; change π.ρ _ (π.ρ _ _) = _; rw [← ρ_mul, inv_mul_cancel, ρ_one]; rfl)
  comm' x y := show π.ρ _ (π.ρ (f x) y) = π.ρ (g x) (π.ρ _ y) by rw [← ρ_mul, h, ρ_mul]

lemma pull_inner_apply (π : SmRep G) (f g : H →ₜ* G) (a : G) (h) (x : π) :
    π.pull_inner f g a h x = π.ρ a x := rfl

variable {f : H →ₜ* G}

def Sub.unpull (hf : Function.Surjective f) (S : (π.pull f).Sub) : π.Sub where
  toSubmodule := S.toSubmodule
  stable := by
    intro g
    obtain ⟨h,rfl⟩ := hf g
    exact S.stable h

def pullSubEquiv (π : SmRep G) (hf : Function.Surjective f) :
    π.Sub ≃o (π.pull f).Sub where
  toFun := Sub.pull f
  invFun := Sub.unpull hf
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

lemma irred_pull_iff (π : SmRep G) (hf : Function.Surjective f) :
    (π.pull f).Irred ↔ π.Irred :=
  (π.pullSubEquiv hf).symm.isSimpleOrder_iff

lemma Irred.pull (h : π.Irred) (hf : Function.Surjective f) : (π.pull f).Irred :=
  (π.irred_pull_iff hf).mpr h

def Hom.unpull (hf : Function.Surjective f) (T : (π.pull f).Hom (σ.pull f)) : π.Hom σ where
  toLinearMap := T.toLinearMap
  comm' := by
    intro g
    obtain ⟨h,rfl⟩ := hf g
    exact T.comm h

def pullHomEquiv (π σ : SmRep G) (hf : Function.Surjective f) :
    π.Hom σ ≃ₗ[ℂ] (π.pull f).Hom (σ.pull f) where
  toFun := Hom.pull f
  invFun := Hom.unpull hf
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isIso_pull_iff (hf : Function.Surjective f) :
    (π.pull f).IsIso (σ.pull f) ↔ π.IsIso σ :=
  ⟨fun h => ((h.some.toHom.unpull hf).ofBijective h.some.bijective).isIso, IsIso.pull f⟩

end OAI.NumberTheory.Langlands.SmRep
