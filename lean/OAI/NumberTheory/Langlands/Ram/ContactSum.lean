module

public import OAI.NumberTheory.Langlands.Ram.PairGenerator
public import OAI.NumberTheory.Langlands.LocalDifferent
public import Mathlib.FieldTheory.Galois.Basic
import OAI.NumberTheory.Langlands.DerivativeDifferent

/-!
# Sum of contacts

Over all embeddings, the sum away from one fixed embedding is the
different exponent divided by the ramification index. Proven by
factoring the derivative of a monogenic minimal polynomial.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Polynomial

variable {ι : Type}

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma depth_prod {N : Type} [NormedField N] (s : Finset ι) (f : ι → N) :
    depth K (∏ i ∈ s, f i) = ∑ i ∈ s, depth K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, depth_mul, ih]

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]
  {M : Type} [NormedField M] [IsUltrametricDist M] [Algebra K M] [NormSMulClass K M]

lemma depth_of_ord {x : L} {n : ℕ} (hx : ord L x = n) :
    depth K x = ((n / (ramIndex K L : ℝ) : ℝ) : WithTop ℝ) := by
  have h : x ≠ 0 := by rintro rfl; simp at hx
  rw [← coe_ordInt h, ← WithTop.coe_natCast, WithTop.coe_eq_coe] at hx
  rw [depth_eq_div_ramIndex K L h, hx, Int.cast_natCast]

variable {K}

section

variable [Fintype ι] (f : ι → L →ₐ[K] M) (hf : Function.Injective f)
  (hn : Nat.card ι = Module.finrank K L)

include hf hn

lemma minpoly_factor {x : integers L} (hx : IntegralGen K x) :
    (minpoly K (x : L)).map (algebraMap K M) = ∏ i, (X - C (f i x)) := by
  have := LocalFld.finiteDimensional K L
  have hi : Function.Injective (fun i => f i x) := by
    intro i j h
    change f i x = f j x at h
    apply hf
    rw [← pair_eq_top_iff K, pair_gen K _ _ hx, h, sub_self, depth_zero]
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _)
    ((minpoly.monic (IsIntegral.of_finite _ _)).map _)
  · apply Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hi).set_pairwise _)
    intro i _
    rw [dvd_iff_isRoot, IsRoot, eval_map, ← aeval_def, aeval_algHom_apply, minpoly.aeval, map_zero]
  · rw [natDegree_map, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hn, hx.natDegree_minpoly]

lemma sum_pair_erase [DecidableEq ι] (i : ι) :
    ∑ j ∈ Finset.univ.erase i, pair K (f i) (f j) =
      ((diffExp K L / (ramIndex K L : ℝ) : ℝ) : WithTop ℝ) := by
  obtain ⟨x, hx⟩ := exists_integralGen K L
  simp_rw [pair_gen K _ _ hx]
  rw [← depth_prod, ← depth_of_ord K hx.ord_derivative]
  have hm := minpoly_factor f hf hn hx
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hm
  rw [depth_eq_depth, ← emb_norm (f i) (aeval _ _), ← aeval_algHom_apply, aeval_def, ← eval_map,
    ← derivative_map, hm, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

lemma sum_pair (i : ι) :
    ∑ j, (pair K (f i) (f j)).untopD 0 = diffExp K L / (ramIndex K L : ℝ) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), pair_self, WithTop.untopD_top, add_zero]
  rw [← WithTop.coe_eq_coe, WithTop.coe_sum, ← sum_pair_erase f hf hn i]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : pair K (f i) (f j) ≠ ⊤ := by
    rw [Ne, pair_eq_top_iff, hf.eq_iff]
    exact (Finset.mem_erase.mp hj).1.symm
  obtain ⟨z, e⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← e]
  rfl

end

theorem sum_pair_emb [FiniteDimensional K L] [IsAlgClosed M] (f : L →ₐ[K] M) :
    ∑ g : L →ₐ[K] M, (pair K f g).untopD 0 = diffExp K L / (ramIndex K L : ℝ) :=
  sum_pair id Function.injective_id (by rw [Nat.card_eq_fintype_card, AlgHom.card]) f

variable (K L)

theorem sum_contactR [FiniteDimensional K L] [IsGalois K L] :
    ∑ σ : Gal(L/K), contactR σ = diffExp K L / (ramIndex K L : ℝ) := by
  rw [← sum_pair (fun σ : Gal(L/K) => σ.toAlgHom)
    (fun _ _ h => by have H := DFunLike.congr_fun h; exact AlgEquiv.ext H)
    (IsGalois.card_aut_eq_finrank K L) 1]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pair_comm]
  rfl

end OAI.NumberTheory.Langlands.Ram
