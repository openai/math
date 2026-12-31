module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Dilation
import OAI.NumberTheory.Langlands.ED.Average
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# Capacity and degree at the bulk test width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ED ArithmeticIntersections Arith Filter Topology Plates

variable {R : Arith}

private lemma shade [R.Coherent] (A : R.B) (a : brank A = 1) (m : ℝ) (h : bdeg A ≤ m) :
    R.capacity (-m) (R.obj A) ≤ spread A := by
  have k : -m ≤ -Bundle.avg A := by rwa [neg_le_neg_iff, avg_eq, a, div_one]
  refine le_trans (R.capacity_monotone _ k) ?_
  rw [spread, a, div_one]
  change R.capacity _ (Bundle.obj A) ≤ _
  erw [Bundle.capacity_eq_dPlus, neg_neg, Bundle.dAbs]
  exact le_add_of_nonneg_right (Bundle.dNeg_nonneg ..)

variable [Division] [PencilExtension.{0}] {d : ℕ}
  {s : Scalar R} (hs : s.Valid)
include hs

private lemma avg [R.Coherent] {A : StampDiag d R}
    (h : s.Horizontal A) (hr : brank (A 0) = 1) {n : ℕ} (hn : 0 < n) :
    exposure A n / n^2 =
      bdeg (A 0) / n^2 + 8 * ∑ i, (gram A (rowC i) (rowC i)).re := by
  let k : ℚ := n^2 * 8
  have aux (I : Finset (Stamp d)) :
      Bundle.avg (A (k • ∑ i ∈ I, Width.sq (stampRow i))) =
        Bundle.avg (A 0) + k * ∑ i ∈ I, (gram A (rowC i) (rowC i)).re := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, smul_add, add_comm (k • _),
        h.avg_add_sq hs, ih, mul_add]
      exact (add_assoc _ _ _).trans (congrArg (_ + ·) (add_comm _ _))
  have eq := aux Finset.univ
  have w : tollSize d n = k • ∑ i, Width.sq (stampRow i) := by
    unfold tollSize bulk scale k stampRow
    rw [Width.sum_sq_single_one, ← add_smul, ← mul_smul]
    norm_num
  rw [← w, avg_eq, avg_eq, h.rank hs, hr, div_one, div_one] at eq
  rw [exposure, eq]
  unfold k
  push_cast
  field_simp

variable [Compatible R] [Concentration] [Division.Laws]

theorem shade_scale (A : ℕ → StampDiag d R) (g : (Stamp d → ℂ) → ℝ)
    (h : ∀ i, s.Horizontal (A i)) (hr : ∀ i, brank (A i 0) = 1)
    (hg : ∀ x, Tendsto (fun i => (gram (A i) x x).re) atTop (𝓝 (g x)))
    (hv : ∀ x, Tendsto (fun i => ‖s.vec (A i) x‖^2) atTop (𝓝 (g x)))
    {B : ℝ} (hb : 8 * ∑ i, g (rowC i) < 16 * B^2) :
    (∃ l, Tendsto (fun p => exposure (A p.1) p.2 / p.2^2) grows (𝓝 l)) ∧
    Tendsto (fun p => flare (A p.1) (span B p.2) p.2 / p.2^2) grows (𝓝 0) := by
  have e : Tendsto (fun p => exposure (A p.1) p.2 / p.2^2) grows
      (𝓝 (0 + 8 * ∑ i, g (rowC i))) :=
    ((grows_zero (fun i => bdeg (A i 0))).add
      ((tendsto_finsetSum _ fun i _ => (hg (rowC i)).comp grows_fst).const_mul 8)).congr'
      (grows_pos.mono fun p hp => (avg hs (h _) (hr _) hp).symm)
  rw [zero_add] at e
  refine ⟨⟨_,e⟩, ?_⟩
  have c := spread_scale hs h (fun x => ⟨_,hg x,hv x⟩) (bulk d + bulk d)
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (R.capacity_nonneg ..) (sq_nonneg _)) ?_ c
  filter_upwards [grows_pos, e.eventually (ge_mem_nhds hb)] with p hp hle
  exact div_le_div_of_nonneg_right (shade _ (((h _).rank hs _).trans (hr _)) _
    ((div_le_iff₀ (by positivity)).mp hle)) (sq_nonneg _)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
