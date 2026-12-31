module

public import OAI.NumberTheory.Langlands.Prism.PrismLayer
public import OAI.NumberTheory.Langlands.PairInd
public import OAI.Probability.Langlands.Call

/-!
# Fee of specializing an opposite score

For P1 calculus:portable. If opposite *cuts* of a signed pair of scores
specialize disjointly, we compare the charge on an arbitrary cut, specialized
at the send of one score, to the pairing of the cut with the other score.
-/

public section

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands.Prism

open Probability.Langlands

variable {L X : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [Lattice X] [Ranked X] [BT X] {o : X} {F : Score L} (R : Prism L o)

/-- Upper bound on charge if the grade at each level of the modification is
disjoint from the specialized corresponding opposite level. We compare
*gap drops*, controlled by disjointness, to *call drops*, controlled by the
level ranks of the score, on arbitrary intervals; then mesh-refine. -/
theorem fee_le_negative_pair {a b : ℝ} (hab : a ≤ b) {z : X} (hz : shift o a ≤ z)
    (hf : F.L1)
    (h : ∀ ⦃s t⦄, a ≤ s → s < t → t ≤ b →
      ((z ⊔ shift o s) ⊓ shift o t) ⊓ R.strip s t (F.gt (-s)) ≤ shift o s)
    (x : L) :
    R.fee z a b x ≤ -(F.pair (.ind x)) + callPayoff (F.cutLaw x) (-a) := by
  let y := R.strip a b x ⊓ z
  have cost {s t : ℝ} (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) :
      gap y (shift o s) - gap y (shift o t) ≤ (t - s) * (rk x - rk (F.gt (-s) ⊓ x)) := by
    let u := (y ⊔ shift o s) ⊓ shift o t
    let v := R.strip s t (F.gt (-s) ⊓ x)
    have d : u ⊓ v ≤ shift o s :=
      (inf_le_inf
        (inf_le_inf (sup_le_sup (show y ≤ z from inf_le_right) le_rfl) le_rfl)
        (R.strip_mono s t inf_le_left)).trans (h hs hst ht)
    have ub : u ⊔ v ≤ R.strip s t x := by
      refine sup_le ?_ (R.strip_mono _ _ inf_le_right)
      rw [← R.inf_strip_right hst.le ht, ← R.sup_strip_left hs]
      exact inf_le_inf (sup_le_sup inf_le_left le_rfl) le_rfl
    have r := add_le_add (rk_mono ub) (rk_mono d)
    rw [rk_sup_add_rk_inf] at r
    unfold v at r
    rw [R.rk_strip hst.le, R.rk_strip hst.le] at r
    rw [gap_drop y (shift_mono le_rfl hst.le)]
    change rk u - _ ≤ _
    linarith only [r]
  have hμ := hf.integrable_cutLaw x
  let f (t : ℝ) := gap y (shift o t) - callPayoff (F.cutLaw x) (-t) + t * rk x
  have ineq : f a ≤ f b := by
    refine le_of_costed_drop f (fun s ↦ -rk (F.gt (-s) ⊓ x)) hab fun s t hs hst ht ↦ ?_
    have c := (callSecants_callPayoff hμ (neg_lt_neg hst)).1
    rw [Score.cutLaw_real_Ioi] at c
    dsimp only [f]
    linarith only [cost hs hst ht, c]
  have ya : shift o a ≤ y := le_inf (R.le_strip ..) hz
  have yb : y ≤ shift o b := inf_le_left.trans (R.strip_le hab x)
  dsimp only [f] at ineq
  rw [gap_eq, sup_eq_left.mpr ya, gap_eq, sup_eq_right.mpr yb, sub_self] at ineq
  rw [fee_evaluate, Score.pair_ind]
  have c := callPayoff_sub_reflect hμ (-b)
  rw [Score.cutLaw_real_univ, neg_neg] at c
  linarith only [ineq, c, callPayoff_nonneg ((F.cutLaw x).map Neg.neg) b]

end OAI.NumberTheory.Langlands.Prism
