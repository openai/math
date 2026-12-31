module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Coupon
public import OAI.NumberTheory.Langlands.Meter.Proj
import OAI.NumberTheory.Langlands.Meter.Cell

/-!
# Reading events on a budget
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open MeasureTheory Set ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {S : Type} [MeasurableSpace S] {R : Arith} {X : R.Bundle}
variable {m : Meter X.Cut S} {e d : Set S} {a b : ℝ}

/-- Joint budget for mass and quotient-cost of reading an event. -/
structure Paid (m : Meter X.Cut S) (e : Set S) (a : ℝ) : Prop where
  measurableSet : MeasurableSet e
  measure_le : m.measure.real e ≤ a
  price : Price X (m.cell eᶜ) a

namespace Paid

lemma mono (h : Paid m e a) (le : a ≤ b) : Paid m e b :=
  ⟨h.measurableSet,h.measure_le.trans le,h.price.mono le⟩

lemma empty : Paid m ∅ 0 :=
  ⟨.empty, by simp,by simpa using Price.top X⟩

lemma union (h : Paid m e a) (g : Paid m d b) (disj : Disjoint e d) :
    Paid m (e ∪ d) (a+b) := by
  refine ⟨h.measurableSet.union g.measurableSet,(measureReal_union_le ..).trans
    (add_le_add h.measure_le g.measure_le),?_⟩
  rw [compl_union,m.cell_inter h.measurableSet.compl g.measurableSet.compl]
  refine h.price.inf g.price ?_
  rw [← m.cell_union h.measurableSet.compl g.measurableSet.compl,← compl_inter,
    disjoint_iff_inter_eq_empty.mp disj,compl_empty,m.cell_univ]

lemma iUnion {ι : Type} [Fintype ι] {u : ι → Set S} {f : ι → ℝ}
    (h : ∀ i, Paid m (u i) (f i))
    (d : Pairwise (Function.onFun Disjoint u)) :
    Paid m (⋃ i, u i) (∑ i, f i) := by
  classical
  suffices ∀ s : Finset ι, Paid m (⋃ i ∈ s, u i) (∑ i ∈ s, f i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using empty
  | insert i s n ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert n]
    refine (h i).union ih ?_
    rw [disjoint_iUnion_right]
    exact fun _ => disjoint_iUnion_right.mpr fun g => d (ne_of_mem_of_not_mem g n).symm

lemma nonneg (h : Paid m e a) : 0 ≤ a := measureReal_nonneg.trans h.measure_le

lemma of_coupon (he : MeasurableSet e) (mass : (len _).rk (m.proj e) ≤ a)
    (pay : Coupon X (m.proj e) a) : Paid m e a := by
  refine ⟨he,?_,m.proj_ker he ▸ pay.price⟩
  rw [m.measureReal_apply he,Sb.rk_bot,sub_zero,← m.proj_range]
  exact mass

lemma rational_limit [R.Coherent] (he : MeasurableSet e)
    (u : ℕ → Set S) (sub : ∀ n, u n ⊆ e) (inc : ∀ n, u n ⊆ u (n+1))
    (ini : Paid m (u 0) a) (f : ℕ → ℝ) (s : Summable f)
    (err : ∀ n, m.measure.real (e \ u n) ≤ f n)
    (step : ∀ n, Paid m (u (n+1) \ u n) (f n)) :
    X.Rational (m.proj e).ker := by
  have cost n : Paid m (u n) (a + ∑ i ∈ Finset.range n, f i) := by
    induction n with
    | zero => simpa using ini
    | succ n ih =>
      simpa [union_sdiff_cancel (inc n),Finset.sum_range_succ,add_assoc] using
        ih.union (step n) disjoint_sdiff_self_right
  rw [m.proj_ker he]
  apply Price.rational
  refine Price.lim (f := atTop) _ (m.tendsto_cell_compl (fun n => (cost n).measurableSet) he ?_)
    (Eventually.of_forall fun n => (cost n).price.mono
      (add_le_add le_rfl (s.sum_le_tsum _ fun i _ => (step i).nonneg)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) s.tendsto_atTop_zero
  change rdist (m.cell (u n)) (m.cell e) ≤ _
  rw [m.rdist_cell (cost n).measurableSet he,symmDiff_of_le (sub n)]
  exact err n

end Paid
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
