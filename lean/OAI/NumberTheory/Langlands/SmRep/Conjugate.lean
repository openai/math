module

public import OAI.NumberTheory.Langlands.SmRep.Twists
public import OAI.NumberTheory.Langlands.SmRep.Irred
public import OAI.NumberTheory.Langlands.SmRep.ExactOp
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Complex conjugation
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ : SmRep G}

/-! `unbar` is the antilinear equivalence conjugate π → π; `bar` its inverse. -/

def bar (π : SmRep G) : π ≃ₗ⋆[ℂ] π.conjugate := π.unbar.symm

@[simp] lemma bar_unbar (π : SmRep G) (x) : π.bar (π.unbar x) = x := rfl

@[simp] lemma unbar_bar (π : SmRep G) (x) : π.unbar (π.bar x) = x := rfl

lemma bar_ρ (π : SmRep G) (g : G) (x : π) :
    π.bar (π.ρ g x) = π.conjugate.ρ g (π.bar x) := rfl

def conjugateConjugate (π : SmRep G) : π.conjugate.conjugate.Iso π :=
  ⟨π.conjugate.unbar.trans π.unbar,fun _ _ => rfl⟩

lemma conjugate_pull (π : SmRep G) (f : H →ₜ* G) :
    (π.pull f).conjugate = π.conjugate.pull f := rfl

def Hom.conjugate (f : π.Hom σ) : π.conjugate.Hom σ.conjugate where
  toLinearMap := σ.bar.toLinearMap.comp (f.toLinearMap.comp π.unbar.toLinearMap)
  comm' g x := congrArg σ.bar (f.comm g (π.unbar x))

lemma Hom.conjugate_apply (f : π.Hom σ) (x) :
    f.conjugate x = σ.bar (f (π.unbar x)) := rfl

def Iso.conjugate (e : π.Iso σ) : π.conjugate.Iso σ.conjugate :=
  ⟨(π.unbar.trans e.toLinearEquiv).trans σ.bar,e.toHom.conjugate.comm⟩

lemma Iso.conjugate_apply (e : π.Iso σ) (x) :
    e.conjugate x = σ.bar (e (π.unbar x)) := rfl

lemma IsIso.conjugate (h : π.IsIso σ) : π.conjugate.IsIso σ.conjugate :=
  h.some.conjugate.isIso

lemma isIso_conjugate_iff : π.conjugate.IsIso σ.conjugate ↔ π.IsIso σ :=
  ⟨fun e => π.conjugateConjugate.symm.isIso.trans
    (e.conjugate.trans σ.conjugateConjugate.isIso), IsIso.conjugate⟩

lemma SES.conjugate {f : π.Hom σ} {g : σ.Hom τ} (h : SES f g) :
    SES f.conjugate g.conjugate where
  injective := σ.bar.injective.comp (h.injective.comp π.unbar.injective)
  exact y := by
    rw [Hom.conjugate_apply, (map_eq_zero_iff _ τ.bar.injective), h.exact]
    exact ⟨fun ⟨x,r⟩ => ⟨π.bar x,congrArg σ.bar r⟩,
      fun ⟨x,r⟩ => ⟨π.unbar x,congrArg σ.unbar r⟩⟩
  surjective := τ.bar.surjective.comp (h.surjective.comp σ.unbar.surjective)

variable (G) in
lemma exactOp_conjugate : ExactOp (fun π : SmRep G => π.conjugate) where
  zero {_} _ := (unbar _).injective.subsingleton
  ses h := .inl h.conjugate.extension

def Sub.conjugate (S : π.Sub) : π.conjugate.Sub :=
  ⟨S.toSubmodule.comap π.unbar.toLinearMap,fun g => S.stable g⟩

lemma Sub.mem_conjugate (S : π.Sub) (x) : x ∈ S.conjugate ↔ π.unbar x ∈ S := Iff.rfl

def conjugateSubEquiv (π : SmRep G) : π.Sub ≃o π.conjugate.Sub where
  toFun := Sub.conjugate
  invFun S := ⟨S.toSubmodule.comap π.bar.toLinearMap,fun g => S.stable g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h _ hx => @h (π.bar _) hx,fun h _ hx => h hx⟩

lemma irred_conjugate_iff : π.conjugate.Irred ↔ π.Irred :=
  π.conjugateSubEquiv.symm.isSimpleOrder_iff

lemma Irred.conjugate (h : π.Irred) : π.conjugate.Irred := irred_conjugate_iff.mpr h

def fixedUnbar (π : SmRep G) (S : Set G) :
    π.conjugate.fixed S ≃ₗ⋆[ℂ] π.fixed S where
  toFun x := ⟨π.unbar x,fun g hg => congrArg π.unbar (x.property g hg)⟩
  invFun x := ⟨π.bar x,fun g hg => congrArg π.bar (x.property g hg)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma fixed_conjugate_equiv (π : SmRep G) (S : Set G) :
    Nonempty (π.conjugate.fixed S ≃ₗ[ℂ] π.fixed S) :=
  nonempty_linearEquiv_of_rank_eq (rank_eq_of_equiv_equiv (starRingEnd ℂ)
    (π.fixedUnbar S).toAddEquiv star_involutive.bijective (π.fixedUnbar S).map_smul')

lemma finrank_fixed_conjugate (π : SmRep G) (S : Set G) :
    Module.finrank ℂ (π.conjugate.fixed S) = Module.finrank ℂ (π.fixed S) :=
  (π.fixed_conjugate_equiv S).some.finrank_eq

lemma Admissible.conjugate (h : π.Admissible) : π.conjugate.Admissible := fun K hk => by
  have := h K hk
  exact Module.Finite.equiv (π.fixed_conjugate_equiv K).some.symm

lemma admissible_conjugate_iff : π.conjugate.Admissible ↔ π.Admissible := by
  refine ⟨fun h K hk => ?_, .conjugate⟩
  have := h K hk
  exact Module.Finite.equiv (π.fixed_conjugate_equiv K).some

end OAI.NumberTheory.Langlands.SmRep
