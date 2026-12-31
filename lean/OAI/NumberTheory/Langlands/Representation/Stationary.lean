module

public import OAI.NumberTheory.Langlands.ArtinSmooth
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Stationary spaces under a group quotient

Let `π : Z → G` be a surjective homomorphism from any group Z
to a topological group G, and let `ρ` be any representation of Z.
Pushing to G (taking kernel invariants), then taking smooth vectors,
gives right adjoint to view a smooth representation of G as
an abstract representation of Z.

For P9 stationary spaces over towers we apply this to an internal
Hom from a parameter to the harmonic space. The finite-level spaces
are fixed points in the internal Hom, and multiplicities under
the G-action are obtained by twisting the parameter before mapping
to the harmonic space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Representation
open _root_.Representation
open Langlands

open scoped _root_.TensorProduct

variable {k G Z U V W : Type*} [Field k] [Group G] [Group Z]
  [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  (ρ : Representation k Z V) (σ : Representation k Z W)

def homFromCongr {ρ : Representation k Z V} {ρ' : Representation k Z U} (e : ρ.Equiv ρ') :
    ρ.IntertwiningMap σ ≃ₗ[k] ρ'.IntertwiningMap σ where
  toFun f := f.comp e.symm.toIntertwiningMap
  invFun f := f.comp e.toIntertwiningMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := DFunLike.ext _ _ fun x => congrArg f (e.toLinearEquiv.symm_apply_apply x)
  right_inv f := DFunLike.ext _ _ fun x => congrArg f (e.toLinearEquiv.apply_symm_apply x)

variable (τ : Representation k Z U)

def twistEval :
    τ.IntertwiningMap (ρ.linHom σ) ≃ₗ[k] (ρ.tprod τ).IntertwiningMap σ where
  toFun f := ⟨TensorProduct.lift f.toLinearMap.flip, fun g => by
    ext x t
    change f (τ g t) (ρ g x) = σ g (f t x)
    rw [f.isIntertwining]
    simp⟩
  invFun b := ⟨(TensorProduct.curry b.toLinearMap).flip, fun g => by
    ext t x
    change b (x ⊗ₜ[k] τ g t) = σ g (b (ρ g⁻¹ x ⊗ₜ[k] t))
    rw [← b.isIntertwining]
    simp⟩
  map_add' _ _ := by ext x t; rfl
  map_smul' _ _ := by ext x t; rfl
  left_inv _ := rfl
  right_inv _ := by ext x t; rfl

lemma twistEval_tmul (f x t) :
    ρ.twistEval σ τ f (x ⊗ₜ[k] t) = f t x := rfl

variable (π : Z →* G) (hπ : Function.Surjective π)

/-- Push along a quotient map. -/
abbrev pushFixed : Representation k G (ρ.fixed π.ker) :=
  ρ.descending π hπ rfl (.refl _ _)

lemma pushFixed_apply (z x) :
    (ρ.pushFixed π hπ (π z) x).val = ρ z x.val :=
  ρ.descending_apply π hπ rfl (.refl _ _) z x

variable [TopologicalSpace G] [IsTopologicalGroup G]

abbrev pushSmooth := (ρ.pushFixed π hπ).smoothPart

lemma smooth_pushSmooth : (ρ.pushSmooth π hπ).Smooth :=
  (ρ.pushFixed π hπ).smooth_smoothPart

lemma pushSmooth_apply (z x) :
    (ρ.pushSmooth π hπ (π z) x).val.val = ρ z x.val.val :=
  ρ.pushFixed_apply π hπ z x.val

def pushSmooth_fixed (S : Subgroup G) (hS : IsOpen (S : Set G)) :
    (ρ.pushSmooth π hπ).fixed S ≃ₗ[k] ρ.fixed (S.comap π) where
  toFun x := ⟨x.val.val.val, (ρ.mem_fixed ..).mpr fun z hz => by
    rw [← pushSmooth_apply, ((ρ.pushSmooth π hπ).mem_fixed ..).mp x.property _ hz]⟩
  invFun x :=
    let v : ρ.fixed π.ker := ⟨x.val, (ρ.mem_fixed ..).mpr fun z hz =>
      ((ρ.mem_fixed ..).mp x.property z (show π z ∈ S by rw [show π z = 1 from hz]; exact S.one_mem))⟩
    have e (g : G) (hg : g ∈ S) : ρ.pushFixed π hπ g v = v := by
      obtain ⟨z,rfl⟩ := hπ g
      apply Subtype.ext
      rw [pushFixed_apply]
      exact (ρ.mem_fixed ..).mp x.property z hg
    ⟨⟨v, Filter.eventually_of_mem (hS.mem_nhds S.one_mem) (fun {_} hg => e _ hg)⟩,
      fun g => Subtype.ext (e _ g.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma pushSmooth_fixed_apply (S hS x) :
    (ρ.pushSmooth_fixed π hπ S hS x).val = x.val.val.val := rfl

variable {δ : Representation k G U} (hδ : δ.Smooth)

/-- Adjunction between pullback and pushing to smooth vectors. -/
def pushSmoothHom :
    δ.IntertwiningMap (ρ.pushSmooth π hπ) ≃ₗ[k] (δ.along π).IntertwiningMap ρ :=
  ((ρ.pushFixed π hπ).smoothPartHom (.id _) IsOpenMap.id hδ).trans
    (ρ.fromLevelEquiv π hπ rfl (.refl _ _) δ)

lemma pushSmoothHom_apply (f t) :
    ρ.pushSmoothHom π hπ hδ f t = (f t).val.val := rfl

/-- Stationary space (ρ the parameter, σ the harmonic space). -/
def StationarySpace := ↥(((ρ.linHom σ).pushFixed π hπ).smoothVectors)

instance : AddCommGroup (ρ.StationarySpace σ π hπ) := by
  unfold StationarySpace; infer_instance

instance : Module k (ρ.StationarySpace σ π hπ) := by
  exact ((ρ.linHom σ).pushFixed π hπ).smoothVectors.module

def stationaryInc : ρ.StationarySpace σ π hπ →ₗ[k] V →ₗ[k] W :=
  ((ρ.linHom σ).fixed π.ker).subtype ∘ₗ
    ((ρ.linHom σ).pushFixed π hπ).smoothVectors.subtype

omit [IsTopologicalGroup G] in
lemma stationaryInc_injective : Function.Injective (ρ.stationaryInc σ π hπ) :=
  Subtype.val_injective.comp Subtype.val_injective

def stationary : Representation k G (ρ.StationarySpace σ π hπ) :=
  (ρ.linHom σ).pushSmooth π hπ

lemma smooth_stationary : (ρ.stationary σ π hπ).Smooth :=
  (ρ.linHom σ).smooth_pushSmooth π hπ

lemma stationaryInc_apply (z x) :
    ρ.stationaryInc σ π hπ (ρ.stationary σ π hπ (π z) x) =
      (ρ.linHom σ) z (ρ.stationaryInc σ π hπ x) :=
  (ρ.linHom σ).pushSmooth_apply π hπ z x

def stationaryHom :
    δ.IntertwiningMap (ρ.stationary σ π hπ) ≃ₗ[k]
      (ρ.tprod (δ.along π)).IntertwiningMap σ :=
  ((ρ.linHom σ).pushSmoothHom π hπ hδ).trans (ρ.twistEval σ _)

lemma stationaryHom_tmul (f x t) :
    ρ.stationaryHom σ π hπ hδ f (x ⊗ₜ[k] t) = ρ.stationaryInc σ π hπ (f t) x := rfl

def stationary_fixed (S : Subgroup G) (hS : IsOpen (S : Set G)) :
    (ρ.stationary σ π hπ).fixed S ≃ₗ[k]
      (ρ.linHom σ).fixed (S.comap π) :=
  (ρ.linHom σ).pushSmooth_fixed π hπ S hS

lemma stationary_fixed_apply (S hS x) :
    (ρ.stationary_fixed σ π hπ S hS x).val = ρ.stationaryInc σ π hπ x := rfl

lemma Smooth.exists_fixed {A : Representation k G U} (h : A.Smooth) (x : U) :
    ∃ S : Subgroup G, IsOpen (S : Set G) ∧ x ∈ A.fixed S := by
  let S : Subgroup G := {
    carrier := {g | A g x = x}
    one_mem' := show A 1 x = x by simp
    mul_mem' := fun {g b} hg hb => by
      change A _ x = x
      rw [map_mul, Module.End.mul_apply, show A b x = x from hb]
      exact hg
    inv_mem' := fun {g} hg => by
      show A g⁻¹ x = x
      simpa using congrArg (A g⁻¹) (show A g x = x from hg).symm }
  exact ⟨S, S.isOpen_of_mem_nhds (h x), fun g => g.property⟩

lemma stationaryInc_range (v) :
    v ∈ (ρ.stationaryInc σ π hπ).range ↔
      ∃ S : Subgroup G, IsOpen (S : Set G) ∧ v ∈ (ρ.linHom σ).fixed (S.comap π) := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨S,hS,hx⟩ := (ρ.smooth_stationary σ π hπ).exists_fixed x
    exact ⟨S,hS,(ρ.stationary_fixed σ π hπ S hS ⟨x,hx⟩).property⟩
  · rintro ⟨S,hS,hv⟩
    obtain ⟨x,hx⟩ := (ρ.stationary_fixed σ π hπ S hS).surjective ⟨v,hv⟩
    exact ⟨x, congrArg Subtype.val hx⟩

end OAI.NumberTheory.Langlands.Representation
