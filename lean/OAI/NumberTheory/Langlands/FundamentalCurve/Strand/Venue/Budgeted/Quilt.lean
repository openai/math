module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Swatch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Seats

/-! Recovery from cell-localized indicators. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

namespace Budgeted
open Filter _root_.Topology

variable [SlopeTensor B.R]
    (P : D.Budgeted)
include P

lemma swatch_flag [Grid L] {t : ℝ} (ht : 0 ≤ t)
    (a : ∀ U, Cell U → ∀ E, MeasurableSet E → E ⊆ U → D.Swatch (flag E t))
    (E) (he : MeasurableSet E) (h : eta L E < ∞) :
    D.Swatch (flag E t) := by
  classical
  obtain ⟨ι,V,w⟩ := seats L
  let A i := E ∩ V i
  have e (i) : MeasurableSet (A i) := he.inter (w.cell i).measurable
  have d : Pairwise (Function.onFun Disjoint A) :=
    fun _ _ hij => (w.disjoint hij).mono inter_subset_right inter_subset_right
  let B' (s : Finset ι) := ⋃ i ∈ s, A i
  have m s : MeasurableSet (B' s) := s.measurableSet_biUnion (fun i _ => e i)
  have sub s : B' s ⊆ E := iUnion₂_subset (fun _ _ => inter_subset_left)
  have r s : D.Swatch (flag (B' s) t) := by
    induction s using Finset.induction_on with
    | empty =>
      have : flag (B' ∅) t = 0 := by ext; simp [B',flag]
      rw [this]; exact swatch_zero D
    | @insert i s hi ih =>
      have : B' (insert i s) = A i ∪ B' s := by simp [B']
      rw [this]
      exact P.swatch_union (a _ (w.cell i) _ (e i) inter_subset_right) ih
        (disjoint_iUnion_right.mpr fun _ => disjoint_iUnion_right.mpr fun hj => d (ne_of_mem_of_not_mem hj hi).symm)
  have l : Tendsto (fun s => eta L (B' s)) atTop (𝓝 (eta L E)) := by
    have k : eta L E = ∑' i, eta L (A i) := by
      conv => lhs; rw [w.sum]
      simp [Measure.sum_apply _ he, Measure.restrict_apply he,A]
    rw [k]
    have k' s : eta L (B' s) = ∑ i ∈ s, eta L (A i) :=
      measure_biUnion_finset (d.set_pairwise _) (fun _ _ => e _)
    simp only [k']
    exact ENNReal.summable.hasSum
  have k : Tendsto (fun s => rollGap (eta L) (flag E t) (flag (B' s) t)) atTop (𝓝 0) := by
    simp only [flag_gap (m _) he h (sub _) ht]
    rw [← sub_self ((eta L).real E * t)]
    exact tendsto_const_nhds.sub (((ENNReal.tendsto_toReal h.ne).comp l).mul_const _)
  refine P.swatch_close (flag_cone he h ht) (fun ε hε => ?_)
  obtain ⟨s,hs⟩ := (k.eventually (gt_mem_nhds hε)).exists
  exact ⟨_,r s,hs⟩

lemma swatches
    (a : ∀ t, 0 ≤ t → ∀ E, MeasurableSet E → eta L E < ∞ → D.Swatch (flag E t))
    {p} (hp : InCone (eta L) p) : D.Swatch p := by
  let N (g : L.Pt → ℝ) := fun x => |g x|
  have n {g} (h : Integrable g (eta L)) : InCone (eta L) (N g) :=
    ⟨fun _ => abs_nonneg _, h.abs⟩
  have e : N p = p := funext fun x => abs_of_nonneg (hp.nonneg x)
  rw [← e]
  refine Integrable.induction (fun g => D.Swatch (N g)) ?_ ?_ ?_ ?_ hp.integrable
  · intro c E he h
    have k : N (E.indicator fun _ => c) = flag E |c| := by
      ext x
      by_cases hx : x ∈ E <;> simp [N,flag,hx]
    rw [k]
    exact a _ (abs_nonneg _) _ he h
  · intro f g d _ _ hf hg
    have k : N (f + g) = N f + N g := by
      ext x
      by_cases hx : f x = 0
      · simp [N,hx]
      · have : g x = 0 := not_not.mp (disjoint_left.mp d hx)
        simp [N,this]
    rw [k]
    exact P.swatch_add hf hg
  · refine isClosed_of_closure_subset fun f hf => ?_
    refine P.swatch_close (n (L1.integrable_coeFn f)) fun ε hε => ?_
    obtain ⟨g,hg,d⟩ := Metric.mem_closure_iff.mp hf ε hε
    refine ⟨_,hg,lt_of_le_of_lt ?_ d⟩
    rw [L1.dist_eq_integral_dist]
    simp only [Real.dist_eq]
    have i := L1.integrable_coeFn f
    have j := L1.integrable_coeFn g
    exact integral_mono (i.abs.sub j.abs).abs (i.sub j).abs fun _ => abs_abs_sub_abs_le_abs_sub ..
  · intro f g h i k
    have c := n (i.congr h)
    refine P.swatch_close c fun ε hε => ⟨_,k,?_⟩
    rwa [(rollGap_zero c k.cone).mpr (h.symm.fun_comp (fun x => |x|))]

end Budgeted
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
