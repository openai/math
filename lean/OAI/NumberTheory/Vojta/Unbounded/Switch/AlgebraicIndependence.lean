module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.GeneratedExpressions
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Algebraic independence and generated transformations

An elementary `Move` on a generic tuple yields a generic tuple,
with nonzero determinant factor. In particular all `Generated` expressions
at such a tuple are nonzero.
-/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Function Polynomial

variable {I K : Type} [Field K] [CharZero K]
variable {x y : I → K} {i j : I} {d : K} {n : ℕ}

lemma mem_others (x : I → K) (h : j ≠ i) : x j ∈ others x i :=
  Algebra.subset_adjoin ⟨j, h, rfl⟩

lemma ne_rat (hx : AlgebraicIndependent ℚ x) (i : I) (a : ℚ) : x i ≠ (a : K) := by
  intro he
  exact hx.transcendental i (he.symm ▸ isAlgebraic_algebraMap a)

lemma transcendental_others (hx : AlgebraicIndependent ℚ x) (i : I) :
    Transcendental (others x i) (x i) :=
  ((AlgebraicIndependent.iff_transcendental_adjoin_image i).mp hx).2

private lemma transcendental_eval (S : Subalgebra ℚ K) {z : K} (hz : Transcendental S z)
    {p : K[X]} (hd : 0 < p.natDegree) (hc : ∀ n, p.coeff n ∈ S) :
    Transcendental S (p.eval z) ∧ (derivative p).eval z ≠ 0 := by
  obtain ⟨q, hq⟩ : ∃ q : S[X], q.map (algebraMap S K) = p :=
    (mem_map_range (algebraMap S K)).mpr (fun n ↦ ⟨⟨_, hc n⟩, rfl⟩)
  subst p
  have hqd : 0 < q.natDegree := hd.trans_le natDegree_map_le
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap]
  refine ⟨hz.aeval _ hqd.ne' ?_, fun he ↦ hz ⟨_, derivative_ne_zero.mpr hqd.ne', he⟩⟩
  rw [mem_nonZeroDivisors_iff_ne_zero, leadingCoeff_ne_zero]
  exact ne_zero_of_natDegree_gt hqd

lemma Separated.ne_zero [Fintype I] (h : Separated x d) (hx : AlgebraicIndependent ℚ x) : d ≠ 0 := by
  obtain ⟨c, rfl⟩ := h
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (sub_ne_zero.mpr (ne_rat hx i _))

variable [DecidableEq I]

lemma others_update (x : I → K) (i : I) (z : K) :
    others (update x i z) i = others x i :=
  congrArg (Algebra.adjoin ℚ) (Set.image_congr fun _ h ↦ update_of_ne h _ _)

lemma ai_update (hx : AlgebraicIndependent ℚ x) {z : K} (ht : Transcendental (others x i) z) :
    AlgebraicIndependent ℚ (update x i z) := by
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image i] at hx ⊢
  constructor
  · have e : (fun j : {j // j ≠ i} ↦ update x i z j) = (fun j : {j // j ≠ i} ↦ x j) :=
      funext fun j ↦ update_of_ne j.prop _ _
    exact e.symm ▸ hx.1
  · rw [← others_update x i z] at ht
    rw [update_self]
    exact ht

private lemma ai_inv (hx : AlgebraicIndependent ℚ x) (i : I) :
    AlgebraicIndependent ℚ (update x i (x i)⁻¹) := by
  apply ai_update hx
  intro h
  apply transcendental_others hx i
  simpa only [inv_inv] using h.inv

private lemma ai_div (hx : AlgebraicIndependent ℚ x) (h : i ≠ j) :
    AlgebraicIndependent ℚ (update x j (x j / x i)) := by
  apply ai_update hx
  intro h'
  apply transcendental_others hx j
  have hi : IsAlgebraic (others x j) (x i) :=
    isAlgebraic_algebraMap (R := others x j) (A := K) ⟨_, mem_others x h⟩
  simpa only [div_mul_cancel₀ _ (hx.ne_zero _)] using h'.mul hi

lemma Move.ai (h : Move x y d n) (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ y := by
  cases h with
  | reflect i a =>
    apply ai_update hx
    intro ht
    apply transcendental_others hx i
    have ha : IsAlgebraic (others x i) (2 * (a : K)) :=
      isAlgebraic_algebraMap (R := others x i) (A := K)
        ⟨_, mul_mem (ofNat_mem _ _) ((others x i).algebraMap_mem a)⟩
    simpa only [sub_sub_cancel] using ha.sub ht
  | invert i => exact ai_inv hx i
  | pair i j hij =>
    rw [update_comm hij]
    simpa only [update_of_ne hij] using ai_inv (ai_div hx hij) i
  | monic i p hm hd hc =>
    exact ai_update hx (transcendental_eval _ (transcendental_others hx i) (by omega) hc).1

lemma Move.ne_zero (h : Move x y d n) (hx : AlgebraicIndependent ℚ x) : d ≠ 0 := by
  cases h with
  | reflect => exact neg_ne_zero.mpr one_ne_zero
  | invert i | pair i =>
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ (hx.ne_zero i))
  | monic i p hm hd hc =>
    exact (transcendental_eval _ (transcendental_others hx i) (by omega) hc).2

lemma Generated.ne_zero [Fintype I] {l : Multiset ℕ} (h : Generated x d l) (hx : AlgebraicIndependent ℚ x) :
    d ≠ 0 := by
  induction h with
  | sep hs => exact hs.ne_zero hx
  | step m _ ih => exact mul_ne_zero (m.ne_zero hx) (ih (m.ai hx))

end OAI.NumberTheory.Vojta.Unbounded.Switch
