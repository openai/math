module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.PrismModel

/-!
# Deficit Lipschitz bound

Momentary deficit is Lipschitz, constant depth (for sum of rank distances).
So to bound changes of loss from below one only needs capture of the
original tuple, not the changed one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {ι : Type*} [Fintype ι]

private lemma rk_gap {L : Type*} [Lattice L] [Ranked L] (a b : L) : rk a - rk b ≤ gap a b :=
  sub_le_sub le_rfl (rk_mono inf_le_right)

lemma _root_.OAI.NumberTheory.Langlands.Prism.deficit_sub_le
    {Z : Type*} [Lattice Z] [Ranked Z] [BT Z] [RankCC Z] {o : Z}
    {L : Type*} [CompleteLattice L] [Ranked L]
    (P : Prism L o) (d : PosReal) (x y : ι → L) :
    P.deficit d x - P.deficit d y ≤ d * ∑ i, rdist (x i) (y i) := by
  rw [Prism.deficit, Prism.deficit, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ d.property.le
  rw [sub_sub_sub_comm, sub_eq_add_neg _ (_ - rk (P.added d y)), neg_sub]
  simp only [rdist, Finset.sum_add_distrib]
  refine add_le_add ((rk_gap ..).trans (gap_iSup x y))
    ((rk_gap ..).trans ((gap_iSup ..).trans (Finset.sum_le_sum fun i _ => ?_)))
  unfold gap
  rw [P.rk_rect, ← P.rk_rect d (y i ⊓ x i)]
  exact sub_le_sub le_rfl (rk_mono (le_inf (P.rect_mono d inf_le_left)
    (P.rect_mono d inf_le_right)))

namespace Prismatic

variable {R : Arith} [R.Coherent] {v : R.Place} {s : Specialization v}
    {len : R.C → ℝ} (h : s.Prismatic len) {X : R.Bundle}

include h

lemma deficit_sub_le (d : PosReal) (x y : ι → X.Cut) :
    s.deficitAt len d X x - s.deficitAt len d X y ≤ d * ∑ i, dist (x i) (y i) := by
  obtain ⟨_,_,_,_,_,_,P,hP⟩ := h X
  rw [hP.deficit, hP.deficit]
  exact P.deficit_sub_le ..

lemma loss_sub_le {d : PosReal} {x y : ι → X.Cut}
    (hx : s.Captured len d X x) (hy : s.FiniteLoss len X y) :
    s.lossAt len X x - s.lossAt len X y ≤ d * ∑ i, dist (x i) (y i) :=
  (sub_le_sub hx.loss.le (hy.deficit_le d)).trans (h.deficit_sub_le d x y)

lemma deficit_continuous (d : PosReal) (X : R.Bundle) :
    Continuous (s.deficitAt len d X : (ι → X.Cut) → ℝ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun y : ι → X.Cut => d.val * ∑ i, dist (y i) (x i)) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (show Filter.Tendsto
    (fun y : ι → X.Cut => d.val * ∑ i, dist (y i) (x i)) _ _ by simpa using hc.tendsto x)
  intro y
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h.deficit_sub_le .., by simpa only [dist_comm] using h.deficit_sub_le d x y⟩

lemma loss_continuousOn (d : PosReal) {B : Set (ι → X.Cut)}
    (hc : ∀ x ∈ B, s.Captured len d X x) :
    ContinuousOn (s.lossAt len X) B :=
  (h.deficit_continuous d X).continuousOn.congr (fun x hx => (hc x hx).loss)

lemma loss_continuous {T : Type*} [TopologicalSpace T] (d : PosReal)
    {f : T → ι → X.Cut} (hf : Continuous f)
    (hc : ∀ t, s.Captured len d X (f t)) :
    Continuous (fun t => s.lossAt len X (f t)) := by
  simp only [(hc _).loss]
  exact (h.deficit_continuous d X).comp hf

end Prismatic

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
