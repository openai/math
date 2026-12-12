module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Logic.Equiv.Fintype

/-!
# Rectangular matrix lemmas
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Matrix Module

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [CommRing R]

theorem det_mul_rect (L : Matrix m n R) (Y : Matrix n m R) :
    (L * Y).det = ∑ r : m → n, (∏ i, L i (r i)) * (Y.submatrix r id).det := by
  change detRowAlternating.toMultilinearMap (fun i => L i ᵥ* Y) = _
  simp_rw [vecMul_eq_sum]
  rw [MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun r _ =>
    MultilinearMap.map_smul_univ _ (fun i => L i (r i)) (fun i => Y (r i))

/-- Clear the extra rows of a rectangular matrix over a PID. -/
theorem exists_rows [DecidableEq n] [IsDomain R] [IsPrincipalIdealRing R]
    (P : Matrix (m ⊕ n) m R) :
    ∃ G : GL (m ⊕ n) R, (G.val * P).submatrix Sum.inr id = 0 := by
  let N := Submodule.span R (Set.range P.col)
  obtain ⟨k, s⟩ := N.smithNormalForm (Pi.basisFun ..)
  obtain ⟨i⟩ : Nonempty (Fin k ↪ m) := Function.Embedding.nonempty_of_card_le (by
    rw [← finrank_eq_card_basis s.bN]
    exact finrank_range_le_card P.col)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ s.f.injective
    (Sum.inl_injective.comp i.injective)
  let b := s.bM.reindex σ
  refine ⟨GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun), ?_⟩
  ext r j
  change ((b.equivFun.toLinearMap.toMatrix') *ᵥ (P.col j)) (.inr r) = 0
  rw [LinearMap.toMatrix'_mulVec]
  change (s.bM.reindex σ).equivFun _ _ = _
  rw [Basis.equivFun_apply, Basis.repr_reindex_apply]
  refine s.repr_eq_zero_of_notMem_range
    ⟨P.col j, Submodule.subset_span ⟨j, rfl⟩⟩ ?_
  rintro ⟨l,hl⟩
  exact Sum.inl_ne_inr ((hσ l).symm.trans ((congrArg σ hl).trans (σ.apply_symm_apply _)))

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
