module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Faint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Paid

/-!
# Paying for ratio-stripes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open MeasureTheory.Langlands

open _root_.MeasureTheory Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    (M : ThinMesh G)


def weight (n : ℕ) (i : Bits M n) := (haarProb G).real (M.cell n i)
lemma weight_nonneg (n i) : 0 ≤ weight M n i := measureReal_nonneg

lemma sum_weight (n) : ∑ i, weight M n i = 1 := by
  unfold weight
  rw [← measureReal_iUnion_fintype (M.pairwise n) (fun i => (M.thin n i).measurableSet),
    M.cover,probReal_univ]

open Classical

variable {M} {n : ℕ} {W : Set G} {A : Set (G × G)}

lemma sum_limited {f : G → G} (h : MeasurePreserving f (haarProb G) (haarProb G))
    (w : MeasurableSet W) (p : Bits M n → Prop)
    (k : ∀ i, p i → M.cell n i ⊆ f ⁻¹' W) :
    (∑ i, if p i then weight M n i else 0) ≤ (haarProb G).real W := by
  let U i := if p i then M.cell n i else ∅
  have eq i : (if p i then weight M n i else 0) = (haarProb G).real (U i) := by
    by_cases h : p i <;> simp [U,h,weight]
  have m i : MeasurableSet (U i) := by
    unfold U; split; exact (M.thin n i).measurableSet; exact .empty
  have s i : U i ⊆ M.cell n i := by unfold U; split <;> simp
  simp_rw [eq]
  rw [← h.measureReal_preimage w.nullMeasurableSet,
    ← measureReal_iUnion_fintype (fun i j e => (M.pairwise n e).mono (s i) (s j)) m]
  refine measureReal_mono (iUnion_subset fun i => ?_)
  unfold U; split; exact k _ ‹_›; exact empty_subset _

lemma stripe_sum (w : MeasurableSet W) (sub : A ⊆ ratio ⁻¹' W)
    (s : Bits M n → ℝ) (pos : ∀ i, 0 ≤ s i) :
    (∑ i, ∑ j, if tile M n i j ⊆ A then
      s i * weight M n j + s j * weight M n i else 0)
      ≤ (∑ i, s i) * (haarProb G).real W * 2 := by
  let p i j := tile M n i j ⊆ A
  have eq i j :
      (if tile M n i j ⊆ A then s i * weight M n j + s j * weight M n i else 0)
       = s i * (if p i j then weight M n j else 0)
         + s j * (if p i j then weight M n i else 0) := by
    unfold p; split <;> simp
  simp_rw [eq,Finset.sum_add_distrib]
  rw [mul_two,Finset.sum_mul]
  apply add_le_add
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨x,m⟩ := M.nonempty n i
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_limited
      ((measurePreserving_mul_left _ x).comp (Measure.measurePreserving_inv _))
      w _ (fun j a y b => @sub (x,y) (a ⟨m,b⟩))) (pos i)
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨y,m⟩ := M.nonempty n j
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_limited
      (measurePreserving_mul_right _ y⁻¹)
      w _ (fun i a x b => @sub (x,y) (a ⟨b,m⟩))) (pos j)

open ArithmeticIntersections Arith

variable {R : Arith} {X : R.Bundle} {m : Meter X.Cut (G × G)} {K : ℝ}

/-- Tile prices controlled by one-dimensional costs, summing to
at most K(n+1). -/
def Bill (m : Meter X.Cut (G × G)) (M : ThinMesh G) (K : ℝ) :=
  ∀ n, ∃ s : Bits M n → ℝ, (∀ i, 0 ≤ s i) ∧ ∑ i, s i ≤ K * (n+1) ∧
    ∀ i j, Paid m (tile M n i j) (s i * weight M n j + s j * weight M n i)

lemma Bill.stripe (h : Bill m M K) (w : MeasurableSet W)
    (r : Resolved M n A) (sub : A ⊆ ratio ⁻¹' W) :
    Paid m A (K * (n+1) * (haarProb G).real W * 2) := by
  obtain ⟨s,pos,l,g⟩ := h n
  refine Paid.mono ?_ ((stripe_sum w sub s pos).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right l measureReal_nonneg) (by norm_num)))
  have : A = ⋃ i, ⋃ j, tile M n i j ∩ A := by
    refine subset_antisymm (fun x u => ?_) (iUnion₂_subset (fun _ _ => inter_subset_right))
    rw [mem_iUnion₂]; exact ⟨_,_,tileAt_mem M n x,u⟩
  nth_rw 1 [this]
  refine Paid.iUnion (fun i => Paid.iUnion (fun j => ?_) ?_) ?_
  · by_cases a : tile M n i j ⊆ A
    · rw [ite_eq_left a,inter_eq_self_of_subset_left a]; exact g i j
    · have b : tile M n i j ∩ A = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun _ k => a (r.full k.1 k.2))
      rw [ite_eq_right a,b]; exact .empty
  · exact fun _ _ e => disjoint_left.mpr (fun _ a b =>
      disjoint_left.mp (M.pairwise n e) a.1.2 b.1.2)
  · refine fun _ _ e => disjoint_left.mpr (fun _ a b => ?_)
    obtain ⟨_,a⟩ := mem_iUnion.mp a
    obtain ⟨_,b⟩ := mem_iUnion.mp b
    exact disjoint_left.mp (M.pairwise n e) a.1.1 b.1.1

lemma Bill.rational [R.Coherent] (h : Bill m M K)
    {e} (he : HasThinBoundary e) :
    X.Rational (m.proj (ratio ⁻¹' e)).ker := by
  obtain ⟨W,w,b,s⟩ := faint M he
  let A := ratio ⁻¹' e
  have c : Summable (fun n : ℕ => K * (↑(n+1 : ℕ)+1) * (haarProb G).real (W n) * 2) :=
    ((s.mul_left K).mul_right 2).congr fun n => by push_cast; ring
  refine Paid.rational_limit (he.measurableSet.preimage measurable_ratio)
    (fun n => lit M n A) (fun _ => lit_sub ..) (fun _ => lit_step ..)
    (h.stripe .univ (lit_resolved ..) (subset_univ _)) _ c ?_ ?_
  · exact fun n => (measureReal_mono (remainder ..)).trans
      (h.stripe (w n) (dark_resolved ..).step (b n)).measure_le
  · intro n
    refine h.stripe (w n) ((lit_resolved ..).diff (lit_resolved ..).step) ?_
    intro x d
    exact b _ (remainder M n A ⟨lit_sub _ _ _ d.1,d.2⟩)

lemma Bill.rat [R.Coherent] (h : Bill m M K) {e} (he : HasThinBoundary e) :
    X.Rat X (m.proj (ratio ⁻¹' e)) := by
  refine projector_rat (m.proj_idem _) (h.rational he) ?_
  rw [← m.proj_compl (he.measurableSet.preimage measurable_ratio)]
  exact h.rational he.compl
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
