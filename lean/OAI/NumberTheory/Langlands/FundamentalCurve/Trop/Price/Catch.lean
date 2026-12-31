module

public import Mathlib.Data.Set.Countable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Term
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price
import OAI.LinearAlgebra.Langlands.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Picking a pencil (`fc:fm:alpha`)
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price

open LinearAlgebra.Langlands

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System WithZero

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- For systems containing 1, all but countably many Vandermonde pencils (based at 1)
achieve the price. -/
public theorem co_price (a : Price k R) (Y : System k R) (hY : 1 ≤ Y) {d : ℕ}
    (b : Fin d → R) (hb : Submodule.span k (Set.range b) = Y.sub) :
    Set.Countable {c : k | a Y.term ≠ a (pair k (∑ i, c ^ i.val • b i))} := by
  classical
  let y (c : k) := ∑ i, c ^ i.val • b i
  let f c := pair k (y c)
  have hmem c : y c ∈ Y.sub :=
    Y.sub.sum_mem fun i _ => Y.sub.smul_mem _
      (hb ▸ Submodule.subset_span (Set.mem_range_self i))
  have hbound (t : Test k R) c : 0 ≤ eval t (f c) ∧ eval t (f c) ≤ eval t Y.term := by
    rw [← exp_le_exp, ← exp_le_exp (a := eval t (f c))]
    simp only [f, exp_zero, exp_eval_pair]
    refine ⟨le_sup_left, sup_le ?_ (Y.val_le _ (hmem _))⟩
    simpa using Y.val_le t (Y.one_le.mp hY)

  have hsum (s : Finset k) :
      ∑ c ∈ s, a (Y.term - f c) ≤ a (d • Y.term) := by
    rw [← map_sum]
    refine a.mono (le_iff.mpr fun t => ?_)
    rw [map_sum, map_nsmul]
    let u := s.filter fun c => eval t (f c) < eval t Y.term
    rw [← Finset.sum_subset (show u ⊆ s from Finset.filter_subset ..) (by
      intro c hc hn
      rw [map_sub, sub_eq_zero]
      symm
      exact (hbound t c).2.antisymm (not_lt.mp fun h => hn (Finset.mem_filter.mpr ⟨hc, h⟩)))]
    apply (Finset.sum_le_sum (g := fun _ => eval t Y.term) (fun c _ => by
      rw [map_sub]; exact sub_le_self _ (hbound _ _).1)).trans
    rw [Finset.sum_const]
    apply nsmul_le_nsmul_left ((hbound t 0).1.trans (hbound _ _).2)
    -- Cardinal bound on indices with loss.
    by_contra! h
    obtain ⟨m, hm, hh⟩ := u.exists_max_image (fun c => eval t (f c))
      (Finset.card_pos.mp ((Nat.zero_le d).trans_lt h))
    obtain ⟨g⟩ : Nonempty (Fin d ↪ u) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h.le)
    let z i := y (g i)
    have le : Y.sub ≤ Submodule.span k (Set.range z) := by
      rw [← hb, Submodule.span_le, Set.range_subset_iff]
      exact mem_of_vandermonde (Subtype.val_injective.comp g.injective) _ b (fun i =>
        Submodule.subset_span (Set.mem_range_self (f := z) i))

    apply (Finset.mem_filter.mp hm).2.not_ge
    rw [← exp_le_exp, Y.bound_iff]
    refine fun x hx => t.span_bound ?_ _ (le hx)
    rintro _ ⟨i, rfl⟩
    apply le_trans _ (exp_le_exp.mpr (hh _ (g i).prop))
    dsimp only [f, z]
    rw [exp_eval_pair]
    exact le_sup_right
  have nn c : 0 ≤ a (Y.term - f c) :=
    a.nonneg (sub_nonneg.mpr <| le_iff.mpr fun t => (hbound t c).2)
  simpa only [Function.support, map_sub, sub_ne_zero] using!
    (summable_of_sum_le nn hsum).countable_support

public theorem catch_pencil (a : Price k R) [Uncountable k]
    (hc : ∀ d (b : Fin d → R), Ideal.span (Set.range b) = ⊤ →
      Set.Countable {c : k | ¬ IsUnit (∑ i, c ^ i.val • b i)})
    (X : System k R) (u : Rˣ) (hu : u.val ∈ X.sub) :
    ∃ v : Rˣ, (u * v).val ∈ X.sub ∧ a X.term = a (pair k v.val) := by
  let Y := single k u⁻¹ * X
  have e : X = single k u * Y := by
    unfold Y; rw [← mul_assoc, ← single_mul, mul_inv_cancel, single_one, one_mul]
  have hY : 1 ≤ Y := by
    rw [← single_one, ← inv_mul_cancel u, single_mul]
    unfold Y
    gcongr
    exact (X.single_le u).mpr hu
  rw [e, term_mul, map_add, term_single, prin_eq, zero_add]
  obtain ⟨d, b, hb⟩ := Y.exists_fin
  let y (c : k) := ∑ i, c ^ i.val • b i
  obtain ⟨c, hc, he⟩ : ∃ c : k, IsUnit (y c) ∧ a Y.term = a (pair k (y c)) := by
    by_contra! h
    apply Set.not_countable_univ (((hc _ b (Y.span_full hb)).union
      (a.co_price Y hY b hb)).mono _)
    classical
    exact fun c _ => if hv : IsUnit (y c) then .inr (h c hv) else .inl hv
  refine ⟨hc.unit, ?_, he⟩
  rw [System.sub_mul]
  refine Submodule.mul_mem_mul ((single_le (single k u) u).mp le_rfl)
    (?_ : y c ∈ Y.sub)
  exact Y.sub.sum_mem (fun i _ => Y.sub.smul_mem _ (hb ▸ Submodule.subset_span
      (Set.mem_range_self i)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price
