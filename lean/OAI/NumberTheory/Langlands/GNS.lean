module

public import OAI.NumberTheory.Langlands.HilbRep.Intertwines.Isometry
import OAI.Analysis.Langlands.HilbRepGram

/-!
# Gram criteria for isomorphism
-/

@[expose] public section

noncomputable section

/-!
## Producing isometries of representations

A convenient criterion using equivariant spanning families and their Gram matrices.
-/

namespace OAI.NumberTheory.Langlands.HilbRep

open Analysis.Langlands

open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G]
  {π σ : HilbRep G} {ι : Type*}

lemma embedding_of_gram (x : ι → π) (y : ι → σ)
    (hx : Dense (Submodule.span ℂ (Set.range x) : Set π))
    (hi : ∀ i j, ⟪x i, x j⟫_ℂ = ⟪y i, y j⟫_ℂ)
    (he : ∀ g i, ∃ j, x j = π.ρ g (x i) ∧ y j = σ.ρ g (y i)) :
    ∃ e : π →ₗᵢ[ℂ] σ, π.Intertwines σ e ∧ ∀ i, e (x i) = y i := by
  obtain ⟨e, he'⟩ := extend_gram x y hx hi
  refine ⟨e, ?_, he'⟩
  intro g
  suffices h : e.toContinuousLinearMap.comp (π.ρ g) =
      (σ.ρ g).comp e.toContinuousLinearMap from DFunLike.congr_fun h
  refine ContinuousLinearMap.ext_on hx ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hxj, hyj⟩ := he g i
  change e (π.ρ g (x i)) = σ.ρ g (e (x i))
  rw [← hxj, he', he', hyj]

lemma exists_iso_of_gram (x : ι → π) (y : ι → σ)
    (hx : Dense (Submodule.span ℂ (Set.range x) : Set π))
    (hy : Dense (Submodule.span ℂ (Set.range y) : Set σ))
    (hi : ∀ i j, ⟪x i, x j⟫_ℂ = ⟪y i, y j⟫_ℂ)
    (he : ∀ g i, ∃ j, x j = π.ρ g (x i) ∧ y j = σ.ρ g (y i)) :
    ∃ e : π ≃ₗᵢ[ℂ] σ, π.Intertwines σ e ∧ ∀ i, e (x i) = y i := by
  obtain ⟨e, he', he''⟩ := embedding_of_gram x y hx hi he
  refine ⟨LinearIsometryEquiv.ofSurjective e ?_, he', he''⟩
  have hspan : Submodule.span ℂ (Set.range y) ≤ e.toLinearMap.range := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, he'' i⟩
  exact fun z => closure_minimal (show _ ⊆ Set.range e from hspan)
    e.isometry.isClosedEmbedding.isClosed_range (hy z)

lemma isIso_of_gram (x : ι → π) (y : ι → σ)
    (hx : Dense (Submodule.span ℂ (Set.range x) : Set π))
    (hy : Dense (Submodule.span ℂ (Set.range y) : Set σ))
    (hi : ∀ i j, ⟪x i, x j⟫_ℂ = ⟪y i, y j⟫_ℂ)
    (he : ∀ g i, ∃ j, x j = π.ρ g (x i) ∧ y j = σ.ρ g (y i)) :
    π.IsIso σ := by
  obtain ⟨e, he', -⟩ := exists_iso_of_gram x y hx hy hi he
  exact ⟨e, he'⟩

end OAI.NumberTheory.Langlands.HilbRep

/-!
## Recovering a cyclic representation from its coefficient

Equality of a single nonzero diagonal matrix coefficient of two irreducible unitary
representations already implies isometric isomorphism. This justifies our encoding of
the unitary dual by sets of such coefficients.
-/

namespace OAI.NumberTheory.Langlands

open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G]
  {π σ : HilbRep G}

namespace HilbRep

lemma embedding_of_coeff (hu : π.Unitary) (hs : σ.Unitary)
    (x : π) (y : σ) (hx : Dense (π.cyclic x : Set π))
    (h : ∀ g, ⟪x, π.ρ g x⟫_ℂ = ⟪y, σ.ρ g y⟫_ℂ) :
    ∃ e : π →ₗᵢ[ℂ] σ, π.Intertwines σ e ∧ e x = y := by
  let a := fun g => π.ρ g x
  let b := fun g => σ.ρ g y
  have hi (g g') : ⟪a g, a g'⟫_ℂ = ⟪b g, b g'⟫_ℂ := by
    unfold a b
    rw [hu.inner_left, hs.inner_left, ← ρ_mul, ← ρ_mul, h]
  obtain ⟨e, he, he'⟩ := embedding_of_gram a b hx hi
    (fun g g' => ⟨g*g', ρ_mul .., ρ_mul ..⟩)
  exact ⟨e, he, by simpa only [a, b, ρ_one] using he' 1⟩

lemma isIso_of_coeff (hu : π.Unitary) (hs : σ.Unitary)
    (hi : π.Irred) (hir : σ.Irred)
    {x : π} {y : σ} (hx : x ≠ 0)
    (h : ∀ g, ⟪x, π.ρ g x⟫_ℂ = ⟪y, σ.ρ g y⟫_ℂ) :
    π.IsIso σ := by
  have := hi.nontrivial
  obtain ⟨_, he, -⟩ := embedding_of_coeff hu hs x y (hi.dense_cyclic hx) h
  exact he.isIso_of_isometry hir

lemma isIso_of_diagonal (hu : π.Unitary) (hs : σ.Unitary)
    (hi : π.Irred) (hir : σ.Irred) (h : π.diagonal = σ.diagonal) :
    π.IsIso σ := by
  have := hi.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  obtain ⟨y, hy⟩ : (fun g => ⟪x, π.ρ g x⟫_ℂ) ∈ σ.diagonal := h.le ⟨x, rfl⟩
  exact isIso_of_coeff hu hs hi hir hx (congrFun hy.symm)

lemma isIso_rep_mkDual (hu : π.Unitary) (hi : π.Irred) :
    π.IsIso (π.mkDual hu hi).rep :=
  isIso_of_diagonal hu (HilbDual.unitary _) hi (HilbDual.irred _)
    (π.mkDual hu hi).diagonal_rep.symm

end HilbRep

namespace HilbDual

variable {τ τ' : HilbDual G}

lemma eq_of_diagonal (h : τ.diagonal = τ'.diagonal) : τ = τ' := by
  cases τ; cases τ'; cases h; rfl

lemma eq_of_isIso (h : τ.rep.IsIso τ'.rep) : τ = τ' :=
  eq_of_diagonal (by simpa only [diagonal_rep] using h.diagonal)

lemma isIso_iff_eq : τ.rep.IsIso τ'.rep ↔ τ = τ' :=
  ⟨eq_of_isIso, by rintro rfl; exact .refl _⟩

lemma mkDual_rep (τ : HilbDual G) : τ.rep.mkDual τ.unitary τ.irred = τ :=
  eq_of_diagonal τ.diagonal_rep

end HilbDual

lemma HilbRep.mkDual_eq_iff (hu : π.Unitary) (hi : π.Irred) (τ : HilbDual G) :
    π.mkDual hu hi = τ ↔ π.IsIso τ.rep := by
  refine ⟨?_, fun h => HilbDual.eq_of_isIso ((isIso_rep_mkDual hu hi).symm.trans h)⟩
  rintro rfl
  exact isIso_rep_mkDual hu hi

end OAI.NumberTheory.Langlands
