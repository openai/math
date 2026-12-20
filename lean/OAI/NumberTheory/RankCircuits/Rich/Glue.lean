module
public import OAI.NumberTheory.RankCircuits.Rich.Supply

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

/-- Merge two dependent families defined on complementary pieces. -/
theorem reunite {I : Obj} (A : I → Sort u) (p : IPred I)
    (l : ∀ i : ISub p, A (ival i))
    (r : ∀ i : ISub (otherSide p), A (ival i)) :
    ∃ x : ∀ i, A i,
      (fun i => x (ival i)) = l ∧ (fun i => x (ival i)) = r := by
  classical
  have back (p : IPred I) (l : ∀ i : ISub p, A (ival i)) :
      ∃ y : ∀ i, i ∈ p → A i, ∀ j h, y (ival j) h = l j := by
    refine ⟨fun i h => (ival_isub i h) ▸ l (isub i h), fun j h => ?_⟩
    have e : isub _ h = j := by standardize; rfl
    refine eq_of_heq ((eqRec_heq _ _).trans ?_)
    rw [e]
  obtain ⟨y,ey⟩ := back p l
  obtain ⟨z,ez⟩ := back _ r
  refine ⟨fun i => if h : i ∈ p then y i h else z i (mem_other.mpr h),
    funext fun i => ?_,funext fun i => ?_⟩
  · have h : ival i ∈ p := by standardize; exact i.property
    simp only [dite_eq_left h,ey]
  · have h : ival i ∉ p := by standardize; exact i.property
    simp only [dite_eq_right h,ez]

theorem ival_cover {I : Obj} {R : I → Prop} (p : IPred I)
    (l : ∀ i : ISub p, R (ival i))
    (r : ∀ i : ISub (otherSide p), R (ival i)) :
    ∀ i, R i := by
  intro i
  by_cases h : i ∈ p
  · rw [←ival_isub _ h]; apply l
  · rw [←ival_isub _ (mem_other.mpr h)]; apply r

end OAI.NumberTheory.RankCircuits.NSA
