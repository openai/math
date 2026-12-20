module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Sharp.Protocols

open NumberField
open Polynomial

variable {F : Type} [Field F]

theorem tc_of_i (h : ∃ x : F, x^2 = -1) : IsTotallyComplex F where
  isComplex _ := by
    obtain ⟨x,hx⟩ := h
    refine InfinitePlace.not_isReal_iff_isComplex.mp fun hr => ?_
    let e := InfinitePlace.embedding_of_isReal hr
    have hh := sq_nonneg (e x)
    rw [← map_pow, hx, map_neg, map_one] at hh
    norm_num at hh

theorem common_field :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      (∃ x : K, x^2 = -1) ∧
      ∀ {F : Type} [Field F] [NumberField F], (∃ x : F, x^2 = -1) → Nonempty (K →+* F) := by
  let p : ℚ[X] := X^2 + 1
  refine ⟨p.SplittingField, inferInstance, {}, ?_, ?_, ?_⟩
  · refine { to_normal := ?_ }
    convert SplittingField.instNormal p
  · have h := SplittingField.splits p
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one, ← C_1] at h
    obtain ⟨x,hx⟩ := h.exists_eval_eq_zero (by rw [degree_X_pow_add_C (by decide)]; decide)
    exact ⟨x, eq_neg_of_add_eq_zero_left (by simpa using hx)⟩
  · rintro F _ _ ⟨x,hx⟩
    refine ⟨(SplittingField.lift p ?_).toRingHom⟩
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one,
      show X^2 + 1 = (X-C x)*(X+C x) by
        rw [mul_comm, ← sq_sub_sq, ← C_pow, hx, map_neg, C_1, sub_neg_eq_add]]
    exact (Splits.X_sub_C _).mul (Splits.X_add_C _)

end OAI.NumberTheory.RankCircuits.Sharp.Protocols
