module

public import OAI.NumberTheory.Transcendence.Eff.VectorSparse
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Effective bases

Access vectors and coordinates from `getE b` for any basis b.
Build via an equivalence, or from vectors via search
(`Vector.basis_of_coe`).

`basisData R M` supplies a finite effective basis. To use it in an algorithm:
* `eff_basis n b : R, M` — obtain `b : Basis (Fin n) R M`,
* `eff_apply Vector.data_basis ...` — supply any basis with a finite
  effective index type,
* `eff_apply Vector.data_equiv ...` — transfer using a linear equiv.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Vector

open Function
open Module (Basis finrank)

scoped macro "VIDX " x:ident* ", " b:term : term =>
  x.foldrM (fun i r => `(ALL ($i:ident : Type*) [ERep $i], $r)) b

scoped macro "VMOD " R:ident x:ident* ", " b:term : term =>
  x.foldrM (fun M r =>
    `(ALL ($M:ident : Type*) [AddCommMonoid $M] [ERep $M] [Module $R $M], $r)) b

scoped macro "VSR " R:ident x:ident* ", " b:term : term =>
  `(VIDX $R, ALL [Semiring $R], VMOD $R $x*, $b)

@[effect low] theorem basis_coe :
    Can (VSR R M, VIDX ι, INPUT b : Basis ι R M, getE ⇑b) := by
  eff_intro' R M ι (b,h)
  eff_apply h eff_fst

@[effect] theorem basis_repr_coe :
    Can (VSR R M, VIDX ι, INPUT b : Basis ι R M, getE ⇑b.repr) := by
  eff_intro' R M ι (b,h)
  eff_apply h eff_snd

@[effect] theorem basis_coord :
    Can (VSR R M, VIDX ι, addOps R ⟶ₑ decEqE ι ⟶ₑ
      INPUT b : Basis ι R M, getE b.coord) := by
  eff_intro' R M ι b i x
  eff_change getE (b.repr x i)
  eff

@[effect] theorem basis_repr :
    Can (VSR R M, VIDX ι, addOps M ⟶ₑ smulOps R M ⟶ₑ
      INPUT b : Basis ι R M, getE b.repr) := by
  eff_intro' R M ι b
  eff_split
  · eff_change getE ⇑b.repr
    eff
  · eff_intro x
    eff_change getE (b.repr.symm x)
    rw [b.repr_symm_apply]
    eff

@[effect] theorem basis_equivFun :
    Can (VSR R M, VIDX ι, ALL [Finite ι],
      addOps R ⟶ₑ addOps M ⟶ₑ smulOps R M ⟶ₑ finData ι ⟶ₑ
      INPUT b : Basis ι R M, getE b.equivFun) := by
  eff_intro' R M ι b
  eff_change getE (b.repr ≪≫ₗ Finsupp.linearEquivFunOnFinite R R ι)
  eff

/-- Compute a basis from its vectors, given semidecidable equality
and enumeration of indices and scalars. -/
theorem basis_of_coe :
    Can (VSR R M, VIDX ι, ALL b : Basis ι R M,
      addOps M ⟶ₑ smulOps R M ⟶ₑ semiEqE M ⟶ₑ
      enumerate ι ⟶ₑ enumerate R ⟶ₑ getE ⇑b ⟶ₑ getE b) := by
  eff_intro' R M ι b
  eff_split
  · eff_change getE ⇑b
    eff
  · eff_intro x
    eff_change getE (b.repr x)
    eff_search_eq fun v => Finsupp.linearCombination R b v = x
    · intro v
      beta_reduce
      rw [← b.repr_symm_apply, LinearEquiv.symm_apply_eq]
    · eff
    · eff

theorem basis_of_repr :
    Can (VSR R M, VIDX ι, ALL b : Basis ι R M,
      getE (1 : R) ⟶ₑ getE b.repr ⟶ₑ getE b) := by
  eff_intro' R M ι b
  eff_split
  · eff_intro i
    eff_change getE (b.repr.symm (Finsupp.single i 1))
    eff
  · eff_change getE ⇑b.repr
    eff

@[effect] theorem basis_map :
    Can (VSR R M N, VIDX ι,
      INPUT (b : Basis ι R M) (e : M ≃ₗ[R] N), getE (b.map e)) := by
  eff_intro' R M N ι b e
  eff_split
  · eff_intro i
    eff_change getE (e (b i))
    eff
  · eff_intro x
    eff_change getE (b.repr (e.symm x))
    eff

@[effect] theorem basis_reindex :
    Can (VSR R M, VIDX ι κ,
      INPUT (b : Basis ι R M) (e : ι ≃ κ), getE (b.reindex e)) := by
  eff_intro' R M ι κ b e
  eff_split
  · eff_intro i
    eff_change getE (b.reindex e i)
    rw [Basis.reindex_apply]
    eff
  · eff_intro x
    eff_change getE ((b.reindex e).repr x)
    rw [Basis.repr_reindex, Finsupp.equivMapDomain_eq_mapDomain]
    eff

@[effect] theorem basis_ofRepr :
    Can (VSR R M, VIDX ι, getE (1 : R) ⟶ₑ
      INPUT e : M ≃ₗ[R] ι →₀ R, getE (Basis.ofRepr e)) := by
  eff_intro' R M ι (e,h)
  eff_apply basis_of_repr
  · eff
  · eff_apply h

@[effect] theorem basis_ofEquivFun :
    Can (VSR R M, VIDX ι, ALL [Finite ι],
      addOps R ⟶ₑ getE (1 : R) ⟶ₑ finData ι ⟶ₑ
      INPUT e : M ≃ₗ[R] ι → R, getE (Basis.ofEquivFun e)) := by
  unfold Basis.ofEquivFun
  eff

@[effect] theorem basis_piFun :
    Can (VSR R, VIDX ι, ALL [Finite ι],
      addOps R ⟶ₑ getE (1 : R) ⟶ₑ finData ι ⟶ₑ getE (Pi.basisFun R ι)) := by
  unfold Pi.basisFun
  eff

@[effect] theorem basis_sparse :
    Can (VSR R, VIDX ι, getE (1 : R) ⟶ₑ
      getE (Finsupp.basisSingleOne (ι := ι) (R := R))) := by
  unfold Finsupp.basisSingleOne
  eff

@[effect] theorem basis_singleton :
    Can (VSR R, VIDX ι, ALL [Unique ι], getE (1 : R) ⟶ₑ finData ι ⟶ₑ
      getE (Basis.singleton ι R)) := by
  eff_intro' R ι
  eff_split
  · eff_intro i
    eff_change getE (Basis.singleton ι R i)
    rw [Basis.singleton_apply]
    eff
  · eff_intro x
    eff_change getE ((Basis.singleton ι R).repr x)
    eff_apply sparse_of_coe
    · eff
    · eff_intro i
      rw [Basis.singleton_repr]
      eff

@[effect] theorem basis_equiv :
    Can (VSR R M N, VIDX ι κ,
      addOps M ⟶ₑ smulOps R M ⟶ₑ addOps N ⟶ₑ smulOps R N ⟶ₑ
      INPUT (b : Basis ι R M) (c : Basis κ R N) (e : ι ≃ κ), getE (b.equiv c e)) := by
  unfold Basis.equiv
  eff

@[effect] theorem basis_constr :
    Can (VSR R M N, VIDX ι, ALL (S : Type*) [Semiring S] [Module S N]
        [SMulCommClass R S N],
      addOps N ⟶ₑ smulOps R N ⟶ₑ
      INPUT b : Basis ι R M, getE (b.constr (M' := N) S)) := by
  eff_intro' R M N ι S b
  eff_split
  · eff_intro f x
    eff_change getE ((b.constr S) f x)
    rw [b.constr_apply]
    eff_change getE (Finsupp.linearCombination R f (b.repr x))
    eff
  · eff_intro g i
    eff_change getE (g (b i))
    eff

@[effect] theorem basis_eq :
    Can (VSR R M, VIDX ι, decEqE M ⟶ₑ listAll ι ⟶ₑ decEqE (Basis ι R M)) := by
  eff_intro' R M ι b c
  rw [← DFunLike.coe_fn_eq]
  eff

@[effect] theorem basis_semi_eq :
    Can (VSR R M, VIDX ι, semiEqE M ⟶ₑ listAll ι ⟶ₑ semiEqE (Basis ι R M)) := by
  eff_intro' R M ι b c
  rw [← DFunLike.coe_fn_eq]
  eff

@[effect] theorem basis_prod :
    Can (VSR R M N, VIDX ι κ, addOps R ⟶ₑ finData ι ⟶ₑ finData κ ⟶ₑ
      getE (0 : M) ⟶ₑ getE (0 : N) ⟶ₑ
      INPUT (b : Basis ι R M) (c : Basis κ R N), getE (b.prod c)) := by
  eff_intro' R M N ι κ b c
  eff_split
  · eff_intro i
    eff_change getE (b.prod c i)
    rw [Basis.prod_apply]
    eff
  · eff_intro x
    eff_change getE ((b.prod c).repr x)
    eff_apply sparse_of_coe
    · eff
    · eff_intro i
      eff_destruct! i with [j] [j]
      · rw [Basis.prod_repr_inl]
        eff
      · rw [Basis.prod_repr_inr]
        eff

@[effect] theorem basis_pi :
    Can (VSR R, VIDX ι, ALL [Fintype ι] (κ : ι → Type*) (M : ι → Type*)
        [∀ i, ERep (κ i)] [∀ i, ERep (M i)] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)],
      addOps R ⟶ₑ finData ι ⟶ₑ (INPUT i, finData (κ i)) ⟶ₑ
      (INPUT i, getE (0 : M i)) ⟶ₑ
      INPUT b : ∀ i, Basis (κ i) R (M i), getE (Pi.basis b)) := by
  classical
  eff_intro' R ι κ M b
  eff_split
  · eff_intro i
    eff_change getE (Pi.basis b i)
    rw [Pi.basis_apply]
    eff
  · eff_intro x
    eff_change getE ((Pi.basis b).repr x)
    eff_apply sparse_of_coe
    · eff
    · eff_intro i
      rw [Pi.basis_repr]
      eff

/-! ## Finite basis data -/

theorem data_open :
    Can (VSR R M, basisData R M ⟶ₑ SOME (n : ℕ) (b : Basis (Fin n) R M), getE n ∧ₑ getE b) := by
  eff_intro' R M +d
  eff_obtain p := d
  eff_use p.1
  eff_use p.2
  eff

/-- Obtain the length `n : ℕ` and `b : Basis (Fin n) R M` of an
effective finite basis. Needs `basisData R M` available by automation. -/
macro &"eff_basis " n:ident b:ident " : " R:term ", " M:term : tactic =>
  `(tactic| (eff_obtain $n:ident $b:ident := data_open ($R) ($M); · eff))

@[effect] theorem data_finrank :
    Can (VSR R M, ALL [StrongRankCondition R],
      basisData R M ⟶ₑ getE (finrank R M)) := by
  eff_intro' R M
  eff_basis n b : R, M
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  eff

theorem data_basis :
    Can (VSR R M, VIDX ι, ALL b : Basis ι R M,
      finData ι ⟶ₑ getE b ⟶ₑ basisData R M) := by
  eff_intro' R M ι b
  eff_obtain n e := can_equiv_fin ι
  · eff
  eff_use ⟨n, b.reindex e.symm⟩
  eff

theorem data_equiv :
    Can (VSR R M N, ALL e : M ≃ₗ[R] N,
      basisData R M ⟶ₑ getE e ⟶ₑ basisData R N) := by
  eff_intro' R M N e
  eff_basis n b : R, M
  eff_use ⟨n, b.map e⟩
  eff

theorem data_enum :
    Can (VSR R M, basisData R M ⟶ₑ addOps M ⟶ₑ smulOps R M ⟶ₑ
      enumerate R ⟶ₑ enumerate M) := by
  eff_intro' R M
  eff_basis n b : R, M
  eff_enum b.repr.symm
  · exact b.repr.symm.surjective
  · eff
  · eff

theorem data_eq :
    Can (VSR R M, basisData R M ⟶ₑ addOps R ⟶ₑ decEqE R ⟶ₑ decEqE M) := by
  eff_intro' R M x y
  eff_basis n b : R, M
  rw [← b.repr.injective.eq_iff, DFunLike.ext_iff]
  eff

theorem data_semi_eq :
    Can (VSR R M, basisData R M ⟶ₑ addOps R ⟶ₑ semiEqE R ⟶ₑ semiEqE M) := by
  eff_intro' R M x y
  eff_basis n b : R, M
  rw [← b.repr.injective.eq_iff, DFunLike.ext_iff]
  eff

@[effect] theorem data_self :
    Can (VSR R, getE (1 : R) ⟶ₑ basisData R R) := by
  eff_intro' R
  eff_use ⟨1, Basis.singleton (Fin 1) R⟩
  eff

@[effect] theorem data_prod :
    Can (VSR R M N, addOps R ⟶ₑ getE (0 : M) ⟶ₑ getE (0 : N) ⟶ₑ
      basisData R M ⟶ₑ basisData R N ⟶ₑ basisData R (M × N)) := by
  eff_intro' R M N
  eff_basis m b : R, M
  eff_basis n c : R, N
  eff_apply data_basis (b := b.prod c) <;> eff

@[effect] theorem data_pi :
    Can (VSR R, VIDX ι, ALL (M : ι → Type*)
        [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, ERep (M i)],
      addOps R ⟶ₑ finData ι ⟶ₑ (INPUT i, getE (0 : M i)) ⟶ₑ
      (INPUT i, basisData R (M i)) ⟶ₑ basisData R (∀ i, M i)) := by
  eff_intro' R ι M +_ +_ +_ +h
  eff_obtain _ e := can_equiv_fin ι
  · eff
  let := Fintype.ofEquiv _ e
  eff_obtain p := can_choose ι (fun i => (Σ n, Basis (Fin n) R (M i))) (fun _ => getE)
  · eff
  · eff_apply h
  eff_apply data_basis (b := Pi.basis (fun i => (p i).2)) <;> eff

/-! ## Linear maps on finite-rank free modules -/

@[effect] theorem linear_enum :
    Can (VSR R M N, basisData R M ⟶ₑ addOps N ⟶ₑ smulOps R N ⟶ₑ enumerate N ⟶ₑ
      enumerate (M →ₗ[R] N)) := by
  eff_intro' R M N
  eff_basis n b : R, M
  eff_enum b.constr ℕ
  · exact (b.constr ℕ).surjective
  · eff
  · eff

@[effect] theorem data_linear :
    Can (VSR R M N, VSR S, ALL [Module S N] [SMulCommClass R S N],
      addOps S ⟶ₑ basisData R M ⟶ₑ addOps N ⟶ₑ smulOps R N ⟶ₑ
      basisData S N ⟶ₑ basisData S (M →ₗ[R] N)) := by
  eff_intro' R M N S
  eff_basis n b : R, M
  eff_apply data_equiv (e := b.constr S) <;> eff

@[effect] theorem linear_eq :
    Can (VSR R M, ALL (S : Type*) [Semiring S], VMOD S N, ALL σ : R →+* S,
      basisData R M ⟶ₑ decEqE N ⟶ₑ decEqE (M →ₛₗ[σ] N)) := by
  eff_intro' R M S N σ f g
  eff_basis n b : R, M
  rw [show f = g ↔ ∀ i, f (b i) = g (b i) from ⟨by rintro rfl; simp, b.ext⟩]
  eff

@[effect] theorem linearEquiv_eq :
    Can (ALL (R : Type*) [Semiring R], VMOD R M, ALL (S : Type*) [Semiring S], VMOD S N,
      ALL (σ : R →+* S) (τ : S →+* R) [RingHomInvPair σ τ] [RingHomInvPair τ σ],
      decEqE (M →ₛₗ[σ] N) ⟶ₑ decEqE (M ≃ₛₗ[σ] N)) := by
  eff_intro' R M S N σ τ f g
  rw [← LinearEquiv.toLinearMap_injective.eq_iff]
  eff

@[effect] theorem linear_semi_eq :
    Can (VSR R M, ALL (S : Type*) [Semiring S], VMOD S N, ALL σ : R →+* S,
      basisData R M ⟶ₑ semiEqE N ⟶ₑ semiEqE (M →ₛₗ[σ] N)) := by
  eff_intro' R M S N σ f g
  eff_basis n b : R, M
  rw [show f = g ↔ ∀ i, f (b i) = g (b i) from ⟨by rintro rfl; simp, b.ext⟩]
  eff

@[effect] theorem linearEquiv_semi_eq :
    Can (ALL (R : Type*) [Semiring R], VMOD R M, ALL (S : Type*) [Semiring S], VMOD S N,
      ALL (σ : R →+* S) (τ : S →+* R) [RingHomInvPair σ τ] [RingHomInvPair τ σ],
      semiEqE (M →ₛₗ[σ] N) ⟶ₑ semiEqE (M ≃ₛₗ[σ] N)) := by
  eff_intro' R M S N σ τ f g
  rw [← LinearEquiv.toLinearMap_injective.eq_iff]
  eff

@[effect] theorem linearEquiv_enum :
    Can (ALL (R : Type*) [Semiring R], VMOD R M N,
      enumerate (M →ₗ[R] N) ⟶ₑ enumerate (N →ₗ[R] M) ⟶ₑ
      semiEqE (M →ₗ[R] M) ⟶ₑ semiEqE (N →ₗ[R] N) ⟶ₑ enumerate (M ≃ₗ[R] N)) := by
  eff_intro' R M N
  eff_enum fun p : {p : ((M →ₗ[R] N) × (N →ₗ[R] M)) //
      p.1.comp p.2 = LinearMap.id ∧ p.2.comp p.1 = LinearMap.id} =>
    LinearEquiv.ofLinearMap p.val.1 p.val.2 p.property.1 p.property.2
  · intro e
    refine ⟨⟨⟨e.toLinearMap,e.symm.toLinearMap⟩, ?_, ?_⟩, rfl⟩ <;> simp
  · eff
  · eff

@[effect] theorem basis_enum :
    Can (VSR R M, VIDX ι, basisData R M ⟶ₑ finData ι ⟶ₑ
      addOps M ⟶ₑ smulOps R M ⟶ₑ semiringOps R ⟶ₑ
      enumerate R ⟶ₑ semiEqE R ⟶ₑ enumerate (Basis ι R M)) := by
  eff_intro' R M ι
  eff_have := data_enum R M
  · eff
  · eff
  · eff
  · eff
  eff_have := data_semi_eq R M
  · eff
  · eff
  · eff
  eff_obtain _ e := can_equiv_fin ι
  · eff
  let := Fintype.ofEquiv _ e
  eff_enum Basis.ofEquivFun
  · exact fun b => ⟨b.equivFun, Basis.ofEquivFun_equivFun b⟩
  · eff
  · eff

/-! ## Tests -/

example :
    Can (VIDX K, ALL [Field K] (M : Type*) [AddCommGroup M] [Module K M] [ERep M],
      VIDX ι, enumField K ⟶ₑ vectorData K M ⟶ₑ finData ι ⟶ₑ
      vectorData K (ι → M) ∧ₑ vectorData K (M →ₗ[K] M) ∧ₑ
      enumerate (Basis ι K M)) := by
  eff

end OAI.NumberTheory.Transcendence.Effective.Vector
