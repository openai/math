module

public import OAI.NumberTheory.Langlands.Tensor.Ops
import Mathlib.Data.Fintype.BigOperators

/-! # Product as pi sheet -/

namespace OAI.NumberTheory.Langlands.Tensor.Sheet



variable {X ι A : Type} [CommMonoid A]

public theorem prod_mk [Fintype ι] {α : ι → Type} [∀ i, Countable (α i)]
    (F : ∀ i, SFormat X (α i)) (v : ∀ i, α i → A) :
    ∏ i, mk (F i) (v i) = mk (.pi F) (fun j => ∏ i, v i (j i)) := by
  revert ι
  apply Fintype.induction_empty_option
  case h_empty =>
    intro α _ F v
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_def, singleton]
    refine reindex (.ofUnique _ _) ?_ ?_ ?_
    all_goals simp [SFormat.triv, finsum_eq_sum_of_fintype]
  case of_equiv =>
    intro ι κ _ e ih α _ F v
    let := Fintype.ofEquiv κ e.symm
    rw [← e.prod_comp, ih (fun i => F (e i)) (fun i => v (e i))]
    symm
    refine reindex (Equiv.piCongrLeft α e).symm ?_ ?_ ?_
    · intro x j k
      simp only [SFormat.pi_fmt, Format.pi_eqAt]
      rw [← e.forall_congr_right]; rfl
    · intro j
      simp only [SFormat.pi_score, finsum_eq_sum_of_fintype]
      exact e.sum_comp (fun i => (F i).score (j i))
    · exact fun j => e.prod_comp (fun i => v i (j i))
  case h_option =>
    intro ι _ ih α _ F v
    rw [Fintype.prod_option, ih (fun i => F (some i)) (fun i => v (some i)), mk_mul]
    symm
    refine reindex .piOptionEquivProd ?_ ?_ ?_
    · intro x j k
      simp only [SFormat.pi_fmt, Format.pi_eqAt, Option.forall]
      rfl
    · intro
      rw [SFormat.pi_score, finsum_eq_sum_of_fintype, Fintype.sum_option, SFormat.prod_score,
        SFormat.pi_score, finsum_eq_sum_of_fintype]
      rfl
    · exact fun j => (Fintype.prod_option (fun i => v i (j i))).symm

public theorem prod_pi [Fintype ι] (x : ι → Sheet X A) :
    ∏ i, x i = (pi x).map (fun v => ∏ i, v i) :=
  calc
    _ = ∏ i, mk (x i).shape (x i).val := by simp
    _ = _ := by rw [prod_mk, pi, map_mk]

end OAI.NumberTheory.Langlands.Tensor.Sheet
