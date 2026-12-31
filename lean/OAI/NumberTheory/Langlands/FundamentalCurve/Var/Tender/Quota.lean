module

public import OAI.NumberTheory.Langlands.Degree.PairTensorLaw
import OAI.NumberTheory.Langlands.Degree.OptCharges
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# A capacity-product bound

For common additional rent t>0, capacity on a rectangle costs no more
than the product of the capacities divided by t, plus errors for positive
initial slope. Proof by a hinge bound integrated against one slope law.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open Probability.Langlands
open Filter MeasureTheory _root_.Topology

variable {L M N : Type} [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M] [CompleteLattice N] [Ranked N]
  [CutOK L] [CutOK M] [CutOK N]
  {D : Degree L} {E : Degree M} {H : Degree N}
  {P : IndepPair L M N}

private lemma chord (D : Degree L) (X : L) (v w x : ℝ) {t} (ht : 0 < t) :
    D.capacity X (v+w+t+x) ≤
      (D.capacity X (v+t) / t) * max (x - -(w+t)) 0 + D.capacity X v +
      rk X * max (x - -w) 0 := by
  have hp := div_nonneg (D.capacity_nonneg X (v+t)) ht.le
  have hr := rk_nonneg X
  rcases le_total (-w) x with h|h
  · rw [max_eq_left (show 0 ≤ x - -w by linarith)]
    have k := D.capacity_sub_le X (show v+t ≤ v+w+t+x by linarith)
    have l := mul_le_mul_of_nonneg_left
      (show t ≤ max (x - -(w+t)) 0 by exact le_max_of_le_left (by linarith)) hp
    rw [div_mul_cancel₀ _ ht.ne'] at l
    linarith [D.capacity_nonneg X v]
  rw [max_eq_right (show x - -w ≤ 0 by linarith),mul_zero,add_zero]
  rcases le_total x (-(w+t)) with k|k
  · rw [max_eq_right (show x - -(w+t) ≤ 0 by linarith), mul_zero, zero_add]
    exact D.capacity_monotone X (by linarith)
  rw [max_eq_left (show 0 ≤ x - -(w+t) by linarith)]
  let a := (x - -(w+t))/t
  have ha : 0 ≤ a := div_nonneg (by linarith) ht.le
  have ha' : a ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
  rw [show v+w+t+x = a*(v+t)+(1-a)*v by unfold a; field_simp; ring]
  refine (D.capacity_convex X (v+t) v ha (by linarith) (by ring)).trans ?_
  exact add_le_add (by unfold a; exact le_of_eq (by ring))
    (mul_le_of_le_one_left (D.capacity_nonneg ..) (by linarith))

private lemma left (h : Degree.PairTensorLaw D E H P)
    (X : L) (v w : ℝ) {t} (ht : 0 < t) :
    H.capacity (P.left X) (v+w+t) ≤
      D.capacity X (v+t) / t * E.capacity ⊤ (w+t) +
      rk (⊤ : M) * D.capacity X v + rk X * E.capacity ⊤ w := by
  rw [h.left.capacity]
  have hi : Integrable (fun x => x) E.hn.law := E.hn_l1
  have hu (r c : ℝ) : Integrable (fun x => r * max (x-c) 0) E.hn.law :=
    ((hi.sub (integrable_const _)).sup (integrable_const _)).const_mul _
  have ih : Integrable (fun x => D.capacity X (v+t) / t * max (x - -(w+t)) 0
      + D.capacity X v) E.hn.law := (hu ..).add (integrable_const _)
  rw [E.capacity_top, E.capacity_top, E.profit_eq_callPayoff, E.profit_eq_callPayoff,
    callPayoff, callPayoff, ← integral_const_mul, ← integral_const_mul,
    ← E.hn.law_real_univ, ← smul_eq_mul (E.hn.law.real _), ← integral_const,
    ← integral_add (hu ..) (integrable_const _),
    ← integral_add ih (hu ..)]
  exact integral_mono (D.integrable_capacity X _ hi)
    (ih.add (hu ..))
    (fun x => chord D X v w x ht)

lemma quota (h : Degree.PairTensorLaw D E H P)
    (X : L) (Y : M) (v w : ℝ) {t} (ht : 0 < t) :
    H.capacity (P.rect X Y) (v+w+t) ≤
      D.capacity X (v+t) / t * E.capacity Y (w+t) +
      rk (⊤ : M) * D.capacity X v + rk X * E.capacity Y w := by
  have hl := E.tendsto_capacity_penalize_top Y
  refine ge_of_tendsto ((((hl _).const_mul _).add_const _).add ((hl _).const_mul _))
    (.of_forall fun s => le_trans ?_ (left (h.swap.penalty_left Y s).swap X v w ht))
  rw [← H.capacity_penalize_of_le (show P.rect X Y ≤ P.right Y from inf_le_right) s]
  exact Degree.capacity_mono _ inf_le_left _

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
