module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic

/-! # Field lemmas for the two source types -/

namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

open IntermediateField Module

variable {k F : Type} [Field k] [Field F] [Algebra k F]

public lemma generates_of_coprime {x y : F}
    (h : Nat.Coprime (finrank k⟮x⟯ F) (finrank k⟮y⟯ F)) :
    k⟮x,y⟯ = ⊤ := by
  apply finrank_eq_one_iff_eq_top.mp
  exact Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd
    (finrank_dvd_of_le_left (adjoin_simple_le_iff.mpr (mem_adjoin_pair_left k x y)))
    (finrank_dvd_of_le_left (adjoin_simple_le_iff.mpr (mem_adjoin_pair_right k x y))))

public lemma fixed_of_adjoin {s : Set F} (gen : adjoin k s = ⊤)
    (σ : F ≃ₐ[k] F) (fix : ∀ x ∈ s, σ x = x) (z : F) :
    σ z = z := by
  have : σ.toAlgHom.comp (⊤ : IntermediateField k F).val = (⊤ : IntermediateField k F).val :=
    algHom_ext_of_eq_adjoin k gen.symm (fun x hx => fix x hx)
  exact AlgHom.congr_fun this ⟨z, trivial⟩

public lemma exists_nontrivial_aut [CharZero k] (x : F) (h : finrank k⟮x⟯ F = 2) :
    ∃ σ : F ≃ₐ[k] F, σ x = x ∧ ¬ ∀ z, σ z = z := by
  have : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : Algebra.IsQuadraticExtension k⟮x⟯ F := ⟨h⟩
  have : Nontrivial (F ≃ₐ[k⟮x⟯] F) := by
    rw [← Finite.one_lt_card_iff_nontrivial, IsGalois.card_aut_eq_finrank, h]
    decide
  obtain ⟨σ, ne⟩ := exists_ne (1 : F ≃ₐ[k⟮x⟯] F)
  refine ⟨σ.restrictScalars k, σ.commutes ⟨x, mem_adjoin_simple_self k x⟩, ?_⟩
  intro e
  exact ne (AlgEquiv.ext e)

open Polynomial in
private lemma rank_le_two (y : F) (gen : k⟮y⟯ = ⊤)
    (t : k) (e : y ^ 2 = algebraMap k F t) :
    1 ≤ finrank k F ∧ finrank k F ≤ 2 := by
  have mon : (X^2 - C t).Monic := monic_X_pow_sub_C _ (by decide)
  have root : aeval y (X^2 - C t) = 0 := by simp [e]
  have int : IsIntegral k y := ⟨_, mon, root⟩
  rw [← finrank_top', ← gen, adjoin.finrank int]
  exact ⟨minpoly.natDegree_pos int, natDegree_le_of_degree_le
    ((minpoly.min k y mon root).trans_eq (degree_X_pow_sub_C (by decide) _))⟩

private lemma pair_rank_le_two (x y : F) (gen : k⟮x, y⟯ = ⊤) (a b : k)
    (e : y^2 = x^3 + algebraMap k F a * x + algebraMap k F b) :
    1 ≤ finrank k⟮x⟯ F ∧ finrank k⟮x⟯ F ≤ 2 := by
  let x' : k⟮x⟯ := ⟨x, mem_adjoin_simple_self k x⟩
  refine rank_le_two y ?_ (x'^3 + algebraMap k _ a * x' + algebraMap k _ b) ?_
  · apply restrictScalars_injective k
    rw [restrictScalars_top, adjoin_simple_adjoin_simple, gen]
  · rw [map_add, map_add, map_pow, map_mul]; exact e

public lemma exists_line_field (k : Type) [Field k] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (x : F),
    (¬ ∃ c : k, algebraMap k F c = x) ∧ finrank k⟮x⟯ F = 1 := by
  refine ⟨RatFunc k, inferInstance, inferInstance, RatFunc.X, ?_,
    finrank_eq_one_iff_eq_top.mpr RatFunc.adjoin_X⟩
  rintro ⟨c, hc⟩
  exact RatFunc.transcendental_X (hc ▸ (isIntegral_algebraMap).isAlgebraic)

private lemma ac_large (k : Type) [Field k] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : IsAlgClosed E) (x : E),
    ¬ ∃ c : k, algebraMap k E c = x := by
  obtain ⟨F, _, _, x, hx, -⟩ := exists_line_field k
  refine ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, algebraMap F _ x, ?_⟩
  rintro ⟨c, hc⟩
  rw [IsScalarTower.algebraMap_apply k F] at hc
  exact hx ⟨c, (algebraMap F _).injective hc⟩

public lemma exists_cubic_field (a b : k) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (x y : F),
      (¬ ∃ c : k, algebraMap k F c = x) ∧
      y ^ 2 = x ^ 3 + algebraMap k F a * x + algebraMap k F b ∧
      1 ≤ finrank k⟮x⟯ F ∧ finrank k⟮x⟯ F ≤ 2 := by
  obtain ⟨E, _, _, _, x, hx⟩ := ac_large k
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (n := 2)
    (x^3 + algebraMap k E a * x + algebraMap k E b) (by decide)
  let x' : k⟮x, y⟯ := ⟨x, mem_adjoin_pair_left k x y⟩
  let y' : k⟮x, y⟯ := ⟨y, mem_adjoin_pair_right k x y⟩
  have e' : y'^2 = x'^3 + algebraMap k _ a * x' + algebraMap k _ b := Subtype.ext hy
  refine ⟨k⟮x, y⟯, inferInstance, inferInstance, x', y', ?_, e', pair_rank_le_two _ _ ?_ a b e'⟩
  · rintro ⟨c, hc⟩
    exact hx ⟨c, congrArg Subtype.val hc⟩
  · apply lift_injective
    rw [lift_adjoin, lift_top, Set.image_insert_eq, Set.image_singleton]

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
