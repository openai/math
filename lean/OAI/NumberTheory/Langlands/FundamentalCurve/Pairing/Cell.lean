module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Mask

/-!
# Dyadic cells
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Forms Set MeasureTheory

def endpoint (n j : ℕ) : ℝ := j * (1/2)^n

theorem endpoint_mono (n : ℕ) : Monotone (endpoint n) := by
  intro i j h
  unfold endpoint
  gcongr

theorem endpoint_split (n j : ℕ) : endpoint (n+1) (2*j) = endpoint n j := by
  unfold endpoint
  push_cast
  ring

theorem endpoint_inc (n j : ℕ) :
    endpoint n (j+1) - endpoint n j = (1/2)^n := by
  unfold endpoint
  push_cast
  ring

/-- Depth n atom j, as a real interval. -/
def cell (n j : ℕ) := Ioc (endpoint n j) (endpoint n (j+1))

namespace cell

theorem measurable (n j : ℕ) : MeasurableSet (cell n j) := measurableSet_Ioc

theorem disjoint {i j : ℕ} (h : i ≠ j) (n : ℕ) : Disjoint (cell n i) (cell n j) := by
  rcases lt_or_gt_of_ne h with hij|hji
  · exact Ioc_disjoint_Ioc_of_le (endpoint_mono n hij)
  · exact (Ioc_disjoint_Ioc_of_le (endpoint_mono n hji)).symm

theorem root : cell 0 0 = Ioc 0 1 := by simp [cell, endpoint]

theorem split (n j : ℕ) :
    cell n j = cell (n+1) (2*j) ∪ cell (n+1) (2*j+1) := by
  unfold cell
  rw [Ioc_union_Ioc_eq_Ioc (endpoint_mono _ (Nat.le_succ _)) (endpoint_mono _ (Nat.le_succ _)),
    show (2*j).succ.succ=2*(j+1) by omega, endpoint_split, endpoint_split]

theorem sub_parent (n j : ℕ) : cell (n+1) j ⊆ cell n (j/2) := by
  rw [split n]
  rcases show 2*(j/2)=j ∨ 2*(j/2)+1=j by omega with h|h
  · rw [h]
    exact subset_union_left
  · rw [h]
    exact subset_union_right

theorem sub_root {n j : ℕ} (h : j < 2^n) : cell n j ⊆ Ioc 0 1 := by
  induction n generalizing j with
  | zero =>
    simp at h
    rw [h, root]
  | succ n ih =>
    rw [pow_succ] at h
    exact (sub_parent n j).trans (ih (by omega))

theorem prob {n j : ℕ} (h : j < 2^n) :
    probability.real (cell n j) = (1/2)^n := by
  rw [Measure.real, probability, Measure.restrict_apply (measurable n j),
    inter_eq_self_of_subset_left (sub_root h), cell, StieltjesFunction.measure_Ioc]
  change (ENNReal.ofReal (endpoint n (j+1) - endpoint n j)).toReal = _
  rw [endpoint_inc, ENNReal.toReal_ofReal (by positivity)]

theorem near_open {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) {s : Set ℝ}
    (ho : IsOpen s) (h : x ∈ s) :
    ∃ n j, cell n j ⊆ s ∧ x ∈ cell n j := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho x h
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show (1:ℝ)/2 < 1 by norm_num)
  have cover m : ∃ j, x ∈ cell m j := by
    induction m with
    | zero => exact ⟨0, by rwa [root]⟩
    | succ m ih =>
      obtain ⟨j,hj⟩ := ih
      rw [split] at hj
      exact hj.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨j,hj⟩ := cover n
  refine ⟨n,j,fun y hy => hsub ?_,hj⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1,hy.2,hj.1,hj.2,endpoint_inc n j]

open MeasurableSpace in
theorem generates {S : Set (Set ℝ)}
    (hm : ∀ t ∈ S, MeasurableSet t)
    (hc : ∀ n j, cell n j ∈ S)
    (hn : ∀ t, MeasurableSet t → Disjoint (Ioc (0 : ℝ) 1) t → t ∈ S) :
    generateFrom S = (inferInstance : MeasurableSpace ℝ) := by
  apply le_antisymm (generateFrom_le hm)
  change borel ℝ ≤ _
  apply generateFrom_le
  intro s (ho : IsOpen s)
  let I := {p : ℕ × ℕ // cell p.1 p.2 ⊆ s}
  have eq : s = (s \ Ioc 0 1) ∪ ⋃ i : I, cell i.val.1 i.val.2 := by
    apply Subset.antisymm _ (union_subset Set.sdiff_subset (iUnion_subset (fun i => i.property)))
    intro x hx
    by_cases hx' : x ∈ Ioc (0 : ℝ) 1
    · obtain ⟨n,j,hsub,hx⟩ := near_open hx' ho hx
      exact .inr (mem_iUnion.mpr ⟨⟨(n,j),hsub⟩, hx⟩)
    · exact .inl ⟨hx,hx'⟩
  rw [eq]
  exact (measurableSet_generateFrom (hn _ (ho.measurableSet.diff measurableSet_Ioc)
    disjoint_sdiff_self_right)).union
    (.iUnion (fun _ => measurableSet_generateFrom (hc _ _)))

end cell
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
