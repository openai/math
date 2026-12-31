module

public import OAI.NumberTheory.Langlands.HilbRep.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Closed subrepresentations
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] {π σ : HilbRep G}

/-- Bundled closed stable subspace. -/
@[ext]
structure Subrep (π : HilbRep G) where
  S : Submodule ℂ π
  closed : IsClosed (S : Set π)
  stable : π.Stable S

namespace Subrep

variable (A : Subrep π)

instance : CompleteSpace A.S := A.closed.completeSpace_coe

instance : PartialOrder (Subrep π) :=
  .lift S fun a b h => by cases a; cases b; cases h; rfl

lemma le_def (A B : Subrep π) : A ≤ B ↔ A.S ≤ B.S := .rfl

/-- Representation on A. -/
def rep : HilbRep G where
  V := A.S
  ρ := {
    toFun := fun g => (π.ρ g).restrict (fun _ => A.stable g)
    map_one' := by
      ext x
      exact π.ρ_one x
    map_mul' := by
      intro g h
      ext x
      exact π.ρ_mul g h x }
  continuous_ρ x := (π.continuous_ρ x).subtype_mk _

lemma unitary (hu : π.Unitary) : A.rep.Unitary := fun g x => hu g (x : A.S).val

/-- Inclusion. -/
def emb : A.rep →ₗᵢ[ℂ] π := A.S.subtypeₗᵢ

lemma intertwines_emb : A.rep.Intertwines π A.emb := fun _ _ => rfl

lemma emb_mem (x : A.rep) : A.emb x ∈ A.S := (x : A.S).property

lemma exists_emb {x : π} (hx : x ∈ A.S) : ∃ y, A.emb y = x :=
  ⟨(⟨x, hx⟩ : A.S), rfl⟩

lemma nontrivial_iff : Nontrivial A.rep ↔ A.S ≠ ⊥ := Submodule.nontrivial_iff_ne_bot

/-- Projection. -/
def proj : π →L[ℂ] A.rep := A.S.orthogonalProjectionOnto

lemma inner_proj_right (x : A.rep) (y : π) :
    ⟪x, A.proj y⟫_ℂ = ⟪A.emb x, y⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

lemma inner_proj_left (x : π) (y : A.rep) :
    ⟪A.proj x, y⟫_ℂ = ⟪x, A.emb y⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _

lemma intertwines_proj (hu : π.Unitary) : π.Intertwines A.rep A.proj := by
  intro g x
  apply ext_inner_left ℂ
  intro y
  rw [inner_proj_right, hu.inner_right, (A.unitary hu).inner_right,
    inner_proj_right, A.intertwines_emb]

/-- Image of an isometric intertwiner. -/
def ofEmbedding (L : σ →ₗᵢ[ℂ] π) (h : σ.Intertwines π L) : Subrep π where
  S := L.toLinearMap.range
  closed := L.isometry.isClosedEmbedding.isClosed_range
  stable g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, h g x⟩

lemma isIso_ofEmbedding (L : σ →ₗᵢ[ℂ] π) (h : σ.Intertwines π L) :
    σ.IsIso (ofEmbedding L h).rep := by
  refine ⟨L.equivRange, fun g x => ?_⟩
  exact (ofEmbedding L h).emb.injective (h g x)

/-- A subrepresentation of A, as subrepresentation of π. -/
def nested (B : Subrep A.rep) : Subrep π :=
  ofEmbedding (A.emb.comp B.emb) (A.intertwines_emb.comp B.intertwines_emb)

lemma isIso_nested (B : Subrep A.rep) : B.rep.IsIso (A.nested B).rep :=
  isIso_ofEmbedding _ _

lemma nested_le (B : Subrep A.rep) : A.nested B ≤ A := by
  rw [le_def]
  rintro _ ⟨x, rfl⟩
  exact A.emb_mem (B.emb x)

lemma emb_mem_nested (B : Subrep A.rep) (x : A.rep) :
    A.emb x ∈ (A.nested B).S ↔ x ∈ B.S := by
  constructor
  · rintro ⟨y, hy⟩
    have e : B.emb y = x := A.emb.injective hy
    exact e ▸ B.emb_mem y
  · intro hx
    obtain ⟨y, rfl⟩ := B.exists_emb hx
    exact ⟨y, rfl⟩

lemma irred_of_minimal (hne : A.S ≠ ⊥)
    (h : ∀ B : Subrep π, B ≤ A → B.S ≠ ⊥ → A ≤ B) :
    A.rep.Irred := by
  refine ⟨A.nontrivial_iff.mpr hne, fun S hc hs => or_iff_not_imp_left.mpr fun hS => ?_⟩
  let B : Subrep A.rep := ⟨S, hc, hs⟩
  have hne' : (A.nested B).S ≠ ⊥ := by
    intro hn
    apply hS
    refine le_bot_iff.mp fun x hx => ?_
    have := (A.emb_mem_nested B x).mpr hx
    rw [hn, Submodule.mem_bot] at this
    exact Submodule.mem_bot _ |>.mpr ((map_eq_zero_iff _ A.emb.injective).mp this)
  have hle : A.S ≤ (A.nested B).S := h _ (A.nested_le B) hne'
  exact top_le_iff.mp fun x _ => (A.emb_mem_nested B x).mp (hle (A.emb_mem x))

/-- Orthogonal complement. -/
def orthogonal (hu : π.Unitary) : Subrep π where
  S := A.Sᗮ
  closed := A.S.isClosed_orthogonal
  stable := by
    intro g x hx y hy
    rw [hu.inner_right]
    exact hx _ (A.stable _ hy)

/-- Closed cyclic subspace. -/
def cyclic (x : π) : Subrep π where
  S := (π.cyclic x).topologicalClosure
  closed := (π.cyclic x).isClosed_topologicalClosure
  stable := (π.stable_cyclic x).closure

lemma mem_cyclic (x : π) : x ∈ (cyclic x).S :=
  (π.cyclic x).le_topologicalClosure (π.mem_cyclic x)

lemma cyclic_le {x : π} (hx : x ∈ A.S) : cyclic x ≤ A := by
  have h : π.cyclic x ≤ A.S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact A.stable g hx
  rw [le_def]
  exact SetLike.coe_subset_coe.mp (closure_minimal (SetLike.coe_subset_coe.mpr h) A.closed)

end Subrep

end OAI.NumberTheory.Langlands.HilbRep
