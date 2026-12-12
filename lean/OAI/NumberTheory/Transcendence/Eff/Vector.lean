module

public import OAI.NumberTheory.Transcendence.Eff.VectorBasis
public import OAI.NumberTheory.Transcendence.Eff.Quot
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Effective finite-dimensional linear algebra

Typically given `enumField K` and `vectorData K M`. We decide
linear independence, subspace membership, injectivity, etc.,
and compute kernels and `vectorData` on subspaces and quotients.

See also VectorBasis (`eff_basis` and `basisData`).
Use `eff_apply Vector.data_enum K M` to enumerate vectors if needed —
there is no generic automation rule as the scalars wouldn't be inferred.

To establish `vectorData` (including decidable equality) for a finite-dimensional
space with effective operations and **semi**decidable equality:
* `Vector.vector_of_basis`: supply basis data (no finiteness condition needed
  here). For producing basis data see VectorBasis.
* `Vector.vector_of_top_li`: supply top (equivalently, finite generators),
  and semidecision of linear independence.
* `Vector.vector_of_finrank_li`: supply enumeration and finite rank,
  and semidecision of linear independence.
* `Vector.vector_of_finrank_top`: supply top (generators) and finite rank.

Conversely with `vectorData`, each of these follows by automation (except
enumeration as above).

Binder macros in scope `OAI.NumberTheory.Transcendence.Effective.Vector`: `VSPACE K M N, ...`
expands hidden parameters for division ring with represented modules, then
asks for `enumField K` and `vectorData K M`, `vectorData K N`. For generic
additive group modules with scalar ring already in context:
`VGMOD R M N, ...` (like `VMOD` but additive group).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Vector

open Function
open Module (Basis finrank)

@[effect low] theorem can_top :
    Can (VSR R M, basisData R M ⟶ₑ getE (⊤ : Submodule R M)) := by
  eff_intro' R M
  eff_basis n b : R, M
  rw [← b.span_eq]
  eff

@[effect] theorem submodule_le :
    Can (ALL (R : Type*) [Semiring R], VMOD R M, INPUT p : Submodule R M,
      ALL q : Submodule R M, getE (fun x : M => x ∈ q) ⟶ₑ getE (p ≤ q)) := by
  eff_intro' R M (p,hp) q
  eff_obtain l hl := hp
  rw [← hl, Submodule.span_le]
  eff_change getE (∀ x ∈ l, x ∈ q)
  eff

@[effect low] theorem submodule_eq :
    Can (ALL (R : Type*) [Semiring R], VMOD R M,
      decLeE (Submodule R M) ⟶ₑ decEqE (Submodule R M)) := by
  eff_intro' R M
  eff_apply can_eq_of_le
  eff

@[effect] theorem can_mem_ker :
    Can (ALL (R : Type*) [Semiring R], VMOD R M N,
      ALL (f : M →ₗ[R] N) (x : M), getE (f x = 0) ⟶ₑ getE (x ∈ LinearMap.ker f)) := by
  simp only [LinearMap.mem_ker]
  eff

scoped macro "VGMOD " R:ident x:ident* ", " b:term : term =>
  x.foldrM (fun M r =>
    `(ALL ($M:ident : Type*) [AddCommGroup $M] [ERep $M] [Module $R $M], $r)) b

scoped macro "VSPACE " K:ident x:ident* ", " b:term : term => do
  let t ← x.foldrM (fun M r => `(vectorData $K $M ⟶ₑ $r)) b
  `(VIDX $K, ALL [DivisionRing $K], VGMOD $K $x*, enumField $K ⟶ₑ $t)

@[effect low] theorem submodule_mem :
    Can (VSPACE K M, INPUT (p : Submodule K M) (x : M), getE (x ∈ p)) := by
  eff_intro' K M p x
  eff_apply can_decide_semi
  · eff
  eff_semi_via ∃ f : M →ₗ[K] K, f x ≠ 0 ∧ p ≤ LinearMap.ker f
  · eff
  · exact ⟨fun ⟨_,ne,h⟩ hx => ne (h hx), Submodule.exists_le_ker_of_notMem⟩

@[effect] theorem can_surjective :
    Can (VSPACE K M N, INPUT f : M →ₗ[K] N, getE (Surjective f)) := by
  eff_intro' K M N f
  rw [← LinearMap.range_eq_top]
  eff

@[effect] theorem can_injective :
    Can (VSPACE K M N, INPUT f : M →ₗ[K] N, getE (Injective f)) := by
  eff_intro' K M N f
  eff_have : enumerate M
  · eff_apply data_enum K M <;> eff
  eff_apply can_decide_semi
  · eff_semi_via ∃ g : N →ₗ[K] M, g.comp f = LinearMap.id
    · eff
    · exact ⟨fun ⟨g,h⟩ x y e => calc
        x = g (f x) := (DFunLike.congr_fun h x).symm
        _ = g (f y) := congrArg g e
        _ = y := DFunLike.congr_fun h y,
        fun hi => f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)⟩
  · unfold Injective
    push Not
    eff

@[effect] theorem can_bijective :
    Can (VSPACE K M N, INPUT f : M →ₗ[K] N, getE (Bijective f)) := by
  unfold Bijective
  eff

@[effect] theorem can_linearCombination :
    Can (VSR R M, VIDX ι, ALL [Fintype ι],
      addOps R ⟶ₑ addOps M ⟶ₑ smulOps R M ⟶ₑ finData ι ⟶ₑ
      INPUT v : ι → M, getE (Fintype.linearCombination R v)) := by
  eff_intro' R M ι v
  rw [← Finsupp.linearCombination_eq_fintype_linearCombination]
  eff

@[effect] theorem can_linearIndependent :
    Can (VSPACE K M, VIDX ι, finData ι ⟶ₑ
      INPUT v : ι → M, getE (LinearIndependent K v)) := by
  eff_intro' K M ι v
  eff_obtain _ e := can_equiv_fin ι
  · eff
  let := Fintype.ofEquiv _ e
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  eff

@[effect] theorem basis_mk :
    Can (VSR R M, VIDX ι,
      addOps M ⟶ₑ smulOps R M ⟶ₑ semiEqE M ⟶ₑ enumerate R ⟶ₑ enumerate ι ⟶ₑ
      INPUT v : ι → M, ALL (li : LinearIndependent R v) (s : _), getE (Basis.mk li s)) := by
  eff_intro' R M ι v li s
  eff_apply basis_of_coe
  · eff
  · eff
  · eff
  · eff
  · eff
  · rw [Basis.coe_mk]
    eff

/-! ## Constructing vector data -/

theorem enum_of_top :
    Can (VSR R M, addOps M ⟶ₑ smulOps R M ⟶ₑ enumerate R ⟶ₑ
      getE (⊤ : Submodule R M) ⟶ₑ enumerate M) := by
  eff_intro' R M
  eff_enum (⊤ : Submodule R M).subtype
  · exact fun x => ⟨⟨x, trivial⟩, rfl⟩
  · eff
  · eff

local macro "GOALSPACE " K:ident M:ident ", " b:term : term =>
  `(VIDX $K, ALL [DivisionRing $K], VGMOD $K $M,
    ALL [Module.Finite $K $M],
    enumField $K ⟶ₑ moduleOps $K $M ⟶ₑ semiEqE $M ⟶ₑ $b)

theorem vector_of_basis :
    Can (VIDX K, ALL [Ring K], VGMOD K M,
      addOps K ⟶ₑ decEqE K ⟶ₑ moduleOps K M ⟶ₑ basisData K M ⟶ₑ vectorData K M) := by
  eff_intro' K M
  eff_have : decEqE M
  · eff_apply data_eq K M <;> eff
  eff

theorem vector_of_semi :
    Can (GOALSPACE K M, enumerate M ⟶ₑ
      (INPUT (n : ℕ) (v : Fin n → M), semi
        (LinearIndependent K v ∧ Submodule.span K (Set.range v) = ⊤)) ⟶ₑ
      vectorData K M) := by
  eff_intro' K M
  eff_obtain p hp : FIND v : (Σ n, Fin n → M),
      LinearIndependent K v.2 ∧ Submodule.span K (Set.range v.2) = ⊤
  · eff_search
    · let b := Module.finBasis K M
      exact ⟨⟨_, b⟩, b.linearIndependent, b.span_eq⟩
    · eff
    · eff
  eff_apply vector_of_basis
  · eff
  · eff
  · eff
  · eff_use ⟨p.1, Basis.mk hp.1 hp.2.ge⟩
    eff

theorem vector_of_top_li :
    Can (GOALSPACE K M, getE (⊤ : Submodule K M) ⟶ₑ
      (INPUT (n : ℕ) (v : Fin n → M), semi (LinearIndependent K v)) ⟶ₑ
      vectorData K M) := by
  eff_intro' K M
  eff_have : enumerate M
  · eff_apply enum_of_top K M <;> eff
  eff_apply vector_of_semi <;> eff

private theorem basis_criterion {K : Type*} {M : Type*} [DivisionRing K]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    {n : ℕ} {v : Fin n → M} :
    (LinearIndependent K v ∧ Submodule.span K (Set.range v) = ⊤) ↔
    n = finrank K M ∧ (LinearIndependent K v ∨ Submodule.span K (Set.range v) = ⊤) := by
  constructor
  · rintro ⟨h,e⟩
    rw [Module.finrank_eq_card_basis (Basis.mk h e.ge)]
    exact ⟨by simp, Or.inl h⟩
  · rintro ⟨rfl,h⟩
    have eq : LinearIndependent K v ↔ Submodule.span K (Set.range v) = ⊤ := by
      rw [linearIndependent_iff_injective_fintypeLinearCombination,
        ← Fintype.range_linearCombination, LinearMap.range_eq_top]
      exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
    rw [eq, or_self] at h
    exact ⟨eq.mpr h,h⟩

theorem vector_of_finrank_li :
    Can (GOALSPACE K M, enumerate M ⟶ₑ getE (finrank K M) ⟶ₑ
      (INPUT (n : ℕ) (v : Fin n → M), semi (LinearIndependent K v)) ⟶ₑ
      vectorData K M) := by
  eff_intro' K M
  eff_apply vector_of_semi
  · eff
  · eff
  · eff
  · eff
  · eff_intro n v
    eff_semi_via n = finrank K M ∧ LinearIndependent K v
    · eff
    · constructor
      · exact fun ⟨h,li⟩ => basis_criterion.mpr ⟨h,Or.inl li⟩
      · exact fun h => ⟨(basis_criterion.mp h).1, h.1⟩

theorem vector_of_finrank_top :
    Can (GOALSPACE K M, getE (⊤ : Submodule K M) ⟶ₑ getE (finrank K M) ⟶ₑ
      vectorData K M) := by
  eff_intro' K M
  eff_apply vector_of_semi
  · eff
  · eff
  · eff
  · eff_apply enum_of_top K M <;> eff
  · eff_intro n v
    eff_semi_via n = finrank K M ∧ Submodule.span K (Set.range v) = ⊤
    · eff
    · constructor
      · exact fun ⟨h,e⟩ => basis_criterion.mpr ⟨h,Or.inr e⟩
      · exact fun h => ⟨(basis_criterion.mp h).1, h.2⟩

/-! ## Subspaces and quotients -/

@[effect] theorem subtype_top :
    Can (ALL (R : Type*) [Semiring R], VMOD R M,
      INPUT p : Submodule R M, getE (⊤ : Submodule R p)) := by
  eff_intro' R M (p,hp)
  eff_obtain l hl := hp
  have h (i) : l.get i ∈ p := by
    rw [← hl]
    exact Submodule.subset_span (l.get_mem i)
  eff_via Submodule.span R (Set.range (fun i => (⟨l.get i, h i⟩ : p)))
  · eff
  · apply Submodule.map_injective_of_injective p.subtype_injective
    rw [p.map_subtype_top, Submodule.map_span, ← Set.range_comp]
    change Submodule.span R (Set.range l.get) = p
    exact (congrArg _ (Set.ext fun _ => List.mem_iff_get.symm)).trans hl

@[effect] theorem submodule_data :
    Can (VSPACE K M, INPUT p : Submodule K M, basisData K p) := by
  eff_intro' K M p
  eff_basis n b : K, M
  have := Module.Finite.of_basis b
  eff_apply vector_of_top_li K p eff_snd eff_snd
  · eff
  · eff
  · eff
  · eff
  · eff_intro m v
    eff_semi_via LinearIndependent K (p.subtype ∘ v)
    · eff
    · exact ⟨LinearIndependent.of_comp p.subtype,
        fun h => h.map' _ p.ker_subtype⟩

@[effect low] theorem submodule_enum :
    Can (VSPACE K M, enumerate (Submodule K M)) := by
  eff_intro' K M
  eff_basis n b : K, M
  have := Module.Finite.of_basis b
  eff_apply SubmoduleEff.enum
  eff_apply data_enum K M <;> eff

@[effect] theorem quot_top :
    Can (ALL (R : Type*) [Ring R], VGMOD R M, ALL p : Submodule R M,
      getE (⊤ : Submodule R M) ⟶ₑ getE (⊤ : Submodule R (M ⧸ p))) := by
  eff_intro' R M p
  rw [← p.range_mkQ]
  eff

@[effect] theorem quot_data :
    Can (VSPACE K M, INPUT p : Submodule K M, basisData K (M ⧸ p)) := by
  eff_intro' K M p
  eff_basis n b : K, M
  have := Module.Finite.of_basis b
  eff_apply vector_of_finrank_top K (M ⧸ p) eff_snd eff_snd
  · eff
  · eff
  · eff
  · eff
  · have h := p.finrank_quotient_add_finrank
    eff_via finrank K M - finrank K p
    · eff
    · omega

@[effect] theorem can_kernel :
    Can (VSPACE K M N, INPUT f : M →ₗ[K] N, getE (LinearMap.ker f)) := by
  eff_intro' K M N f
  eff_basis n b : K, M
  have := Module.Finite.of_basis b
  eff_search_eq fun p => p ≤ LinearMap.ker f ∧
    finrank K (LinearMap.range f) + finrank K p = n
  · have h := f.finrank_range_add_finrank_ker
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at h
    exact fun p => ⟨fun hp => Submodule.eq_of_le_of_finrank_eq hp.1
      (Nat.add_left_cancel (hp.2.trans h.symm)), by rintro rfl; exact ⟨le_rfl,h⟩⟩
  · eff
  · eff

@[effect] theorem can_comap :
    Can (VSPACE K M N, INPUT (f : M →ₗ[K] N) (p : Submodule K N), getE (p.comap f)) := by
  eff_intro' K M N f p
  eff_via LinearMap.ker (p.mkQ.comp f)
  · eff
  · rw [LinearMap.ker_comp, Submodule.ker_mkQ]

@[effect] theorem submodule_inf :
    Can (VSPACE K M, INPUT p q : Submodule K M, getE (p ⊓ q)) := by
  eff_intro' K M p q
  rw [← Submodule.map_comap_subtype]
  eff

@[effect] theorem submodule_disjoint :
    Can (VSPACE K M, INPUT p q : Submodule K M, getE (Disjoint p q)) := by
  eff_intro' K M p q
  rw [disjoint_iff]
  eff

@[effect] theorem submodule_compl :
    Can (VSPACE K M, INPUT p q : Submodule K M, getE (IsCompl p q)) := by
  eff_intro' K M p q
  rw [isCompl_iff, codisjoint_iff]
  eff

/-! ## Tests -/

example : Can (VSPACE K M N, INPUT f : M →ₗ[K] N,
    vectorData K (LinearMap.ker f) ∧ₑ vectorData K (M ⧸ LinearMap.ker f)) := by
  eff

example : Can (VSPACE K M, INPUT p : Submodule K M, FIND q, IsCompl p q) := by
  eff_intro' K M p
  eff_search
  · exact p.exists_isCompl
  · eff
  · eff

end OAI.NumberTheory.Transcendence.Effective.Vector
