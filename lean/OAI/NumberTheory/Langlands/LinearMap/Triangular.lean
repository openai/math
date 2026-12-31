module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Triangular bases

An endomorphism with split characteristic polynomial has upper-triangular matrix in
some basis. Proved by extending a partial basis greedily with a vector that is an
eigenvector modulo the current span; this can be found just by applying linear factors
of the characteristic polynomial in sequence.
-/

public section

namespace OAI.NumberTheory.Langlands.LinearMap
open _root_.LinearMap
open Langlands

open Module Polynomial

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] (f : M →ₗ[K] M)

lemma exists_eigenvector_mod (hs : f.charpoly.Splits) {S : Submodule K M} (h : S ≠ ⊤) :
    ∃ x ∉ S, ∃ a : K, f x - a • x ∈ S := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
    by_contra! ht
    exact h (eq_top_iff.mpr (fun y _ ↦ ht y))
  have hz : aeval f f.charpoly y ∈ S := by
    rw [aeval_self_charpoly, LinearMap.zero_apply]
    exact S.zero_mem
  rw [hs.eq_prod_roots_of_monic f.charpoly_monic] at hz
  generalize f.charpoly.roots = m at hz
  induction m using Multiset.induction_on with
  | empty => exact (hy (by simpa using hz)).elim
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C,
      Module.End.mul_apply] at hz
    let x := aeval f (m.map (fun a ↦ X - C a)).prod y
    by_cases hx : x ∈ S
    · exact ih hx
    · exact ⟨x, hx, a, hz⟩

private lemma exists_triangular_family (hs : f.charpoly.Splits) {n : ℕ} (hn : n ≤ finrank K M) :
    ∃ v : Fin n → M, LinearIndependent K v ∧
      ∀ j (S : Submodule K M), (∀ i ≤ j, v i ∈ S) → f (v j) ∈ S := by
  induction n with
  | zero => exact ⟨0, linearIndependent_empty_type, fun j ↦ Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨v, hv, hv'⟩ := ih (Nat.le_of_succ_le hn)
    have h : Submodule.span K (Set.range v) ≠ ⊤ := by
      have hle : finrank K (Submodule.span K (Set.range v)) ≤ Fintype.card (Fin n) :=
        finrank_range_le_card _
      intro he
      rw [he, finrank_top, Fintype.card_fin] at hle
      exact (Nat.not_lt_of_ge hle) hn
    obtain ⟨x, hx, a, ha⟩ := f.exists_eigenvector_mod hs h
    refine ⟨Fin.snoc v x, hv.finSnoc hx, Fin.lastCases ?_ ?_⟩
    · intro S hS
      rw [Fin.snoc_last]
      have hle : Submodule.span K (Set.range v) ≤ S := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        simpa using hS i.castSucc (Fin.le_last _)
      have hxS : x ∈ S := by simpa using hS _ le_rfl
      simpa using S.add_mem (hle ha) (S.smul_mem a hxS)
    · intro j S hS
      rw [Fin.snoc_castSucc]
      apply hv' j S
      intro i hij
      simpa using hS i.castSucc hij

theorem exists_basis_upperTriangular (hs : f.charpoly.Splits) :
    ∃ b : Basis (Fin (finrank K M)) K M, (toMatrix b b f).BlockTriangular _root_.id := by
  obtain ⟨v, hv, hv'⟩ := exists_triangular_family f hs le_rfl
  let b := Basis.mk hv (hv.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge
  have hb : ⇑b = v := Basis.coe_mk _ _
  refine ⟨b, fun {i j} h ↦ ?_⟩
  rw [toMatrix_apply, hb]
  change f (v j) ∈ ker (b.coord i)
  refine hv' j _ (fun k hk ↦ ?_)
  rw [← hb, mem_ker, Basis.coord_apply, Basis.repr_self]
  exact Finsupp.single_eq_of_ne (lt_of_le_of_lt hk h).ne'

end OAI.NumberTheory.Langlands.LinearMap
