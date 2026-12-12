module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Tangent
import OAI.NumberTheory.Transcendence.Modularity.CNL.BaseChangePS

/-!
# Base change facts for strict CNL algebras

Includes localness after finite local base change and a tensor
kernel lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing
open Algebra.TensorProduct
open scoped TensorProduct

attribute [local instance] rightAlgebra

section

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

lemma tensorLift {C : Type*} [CommRing C] (f : A →+* C) (g : B →+* C)
    (h : ∀ x : R, f (algebraMap R A x) = g (algebraMap R B x)) :
    ∃ F : A ⊗[R] B →+* C, ∀ a b, F (a ⊗ₜ b) = f a * g b := by
  let := (g.comp (algebraMap R B)).toAlgebra
  let f' : A →ₐ[R] C := { f with commutes' := h }
  let g' : B →ₐ[R] C := { g with commutes' := fun _ => rfl }
  exact ⟨(lift f' g' (fun _ _ => .all _ _)).toRingHom, fun _ _ => rfl⟩

lemma incl_mul (a : A) (b : B) :
    algebraMap A (A ⊗[R] B) a * algebraMap B (A ⊗[R] B) b = a ⊗ₜ b := by
  change (a ⊗ₜ[R] 1) * (1 ⊗ₜ[R] b) = _
  rw [tmul_mul_tmul, mul_one, one_mul]

/-- Quotienting both factors and the coefficient ring in a tensor product. -/
lemma tensorQuot {R' A' B' : Type*} [CommRing R'] [CommRing A'] [CommRing B']
    [Algebra R' A'] [Algebra R' B']
    (u : R →+* R') (f : A →+* A') (g : B →+* B')
    (hu : Surjective u) (hf : Surjective f) (hg : Surjective g)
    (hf' : ∀ x, f (algebraMap R A x) = algebraMap R' A' (u x))
    (hg' : ∀ x, g (algebraMap R B x) = algebraMap R' B' (u x)) :
    ∃ F : A ⊗[R] B →+* A' ⊗[R'] B', (∀ a b, F (a ⊗ₜ b) = f a ⊗ₜ g b) ∧ Surjective F ∧
      RingHom.ker F = (RingHom.ker f).map (algebraMap A _) ⊔ (RingHom.ker g).map (algebraMap B _) := by
  let T := A ⊗[R] B
  let T' := A' ⊗[R'] B'
  obtain ⟨F,he⟩ := tensorLift (R := R) ((algebraMap A' T').comp f) ((algebraMap B' T').comp g) (by
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, hf', hg', ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply])
  replace he (a b) := (he a b).trans (incl_mul (f a) (g b))
  refine ⟨F, he, fun t => ?_, le_antisymm ?_ ?_⟩
  · induction t using TensorProduct.inductionOn with
    | add _ _ hx hy =>
        obtain ⟨_,rfl⟩ := hx
        obtain ⟨_,rfl⟩ := hy
        exact ⟨_, map_add ..⟩
    | tmul a b =>
        obtain ⟨a,rfl⟩ := hf a
        obtain ⟨b,rfl⟩ := hg b
        exact ⟨_, he a b⟩
  · let q := Ideal.Quotient.mk ((RingHom.ker f).map (algebraMap A T) ⊔
      (RingHom.ker g).map (algebraMap B T))
    obtain ⟨G,hG⟩ := tensorLift (R := R')
      (f.liftOfSurjective hf ⟨q.comp (algebraMap A T), fun a ha =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left (Ideal.mem_map_of_mem _ ha))⟩)
      (g.liftOfSurjective hg ⟨q.comp (algebraMap B T), fun b hb =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right (Ideal.mem_map_of_mem _ hb))⟩)
      (by
        intro x
        obtain ⟨x,rfl⟩ := hu x
        rw [← hf', ← hg', RingHom.liftOfSurjective_comp_apply, RingHom.liftOfSurjective_comp_apply]
        simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply])
    have comm (t) : G (F t) = q t := by
      induction t using TensorProduct.inductionOn with
      | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
      | tmul a b =>
        rw [he, hG, RingHom.liftOfSurjective_comp_apply, RingHom.liftOfSurjective_comp_apply]
        exact (map_mul q _ _).symm.trans (congrArg q (incl_mul a b))
    intro t ht
    exact Ideal.Quotient.eq_zero_iff_mem.mp (show q t = 0 by rw [← comm, RingHom.mem_ker.mp ht, map_zero])
  · rw [sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    constructor
    · intro a ha
      change F (a ⊗ₜ 1) = 0
      rw [he, RingHom.mem_ker.mp ha, TensorProduct.zero_tmul]
    · intro b hb
      change F (1 ⊗ₜ b) = 0
      rw [he, RingHom.mem_ker.mp hb, TensorProduct.tmul_zero]

end

variable {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
  {R : CNL O} (S : CNL O)

lemma Strict.tensor_presentation [Module.Finite O S] (h : R.Strict) :
    ∃ (n : ℕ) (f : MvPowerSeries (Fin n) S →ₐ[S] S ⊗[O] R), Surjective f := by
  obtain ⟨n,g,hg⟩ := h.presentation
  have := Module.finitePresentation_of_finite (R := O) (M := S)
  let e := (tensorPS O (Fin n) S).symm
  exact ⟨n, (Algebra.TensorProduct.map (AlgHom.id S S) g).comp e.toAlgHom,
    (Algebra.TensorProduct.map_surjective (AlgHom.id S S) g surjective_id hg).comp e.surjective⟩

omit [IsNoetherianRing O] [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O] in
lemma Strict.tensor_nontrivial (h : R.Strict) : Nontrivial (S ⊗[O] R) := by
  let f := IsScalarTower.toAlgHom O (ResidueField O) (ResidueField S)
  let g := lift (IsScalarTower.toAlgHom O S (ResidueField S))
    (f.comp h.aug) (fun _ _ => .all _ _)
  exact g.domain_nontrivial

lemma Strict.tensor_local [Module.Finite O S] (h : R.Strict) : IsLocalRing (S ⊗[O] R) := by
  have := h.tensor_nontrivial S
  obtain ⟨n,f,hf⟩ := h.tensor_presentation S
  exact .of_surjective' f.toRingHom hf

end OAI.NumberTheory.Transcendence.Modularity.CNL
