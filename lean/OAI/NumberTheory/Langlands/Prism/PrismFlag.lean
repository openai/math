module

public import OAI.NumberTheory.Langlands.PrismStrip
public import OAI.NumberTheory.Langlands.FlagScore

/-!
# Specializing a finite score
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Prism

open Set

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (R : Prism L o)
  {n : ℕ} (C : FlagChain L n) (s : Fin n → ℝ)

/-- Join of the base with the strips at heights given by a finite score.
No antitonicity hypothesis needed thanks to flag convention. -/
def display (a : ℝ) : X :=
  (List.finRange n).foldr (fun i t => R.strip a (s i) (C.hi i) ⊔ t) (shift o a)

omit [CutOK L] in
theorem display_le_iff (a : ℝ) (x : X) :
    R.display C s a ≤ x ↔ shift o a ≤ x ∧ ∀ i, R.strip a (s i) (C.hi i) ≤ x := by
  have aux (l : List (Fin n)) :
      l.foldr (fun i t => R.strip a (s i) (C.hi i) ⊔ t) (shift o a) ≤ x ↔
      shift o a ≤ x ∧ ∀ i ∈ l, R.strip a (s i) (C.hi i) ≤ x := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih, and_left_comm]
  simp [display, aux]

open FlagChain in
theorem sends_display {a : ℝ} (ha : ∀ i, a ≤ s i) :
    R.Sends (C.point s) (R.display C s a) := by
  refine R.sends_lower (a := a) ?_ ⟨?_, ?_⟩
  · rw [ge_point, index_last ha, C.cut_last]
  · rintro _ ⟨b,rfl⟩
    obtain ⟨base, strs⟩ := (R.display_le_iff C s a _).mp le_rfl
    dsimp only
    rw [ge_point]
    generalize e : index (fun i => b ≤ s i) = j
    induction j using Fin.cases with
    | zero => rwa [C.cut_zero, strip_bot]
    | succ i => exact (R.strip_mono_right a (index_spec e) _).trans (strs i)
  · intro x hx
    have h (t : ℝ) : R.strip a t (C.cut (index (fun i => t ≤ s i))) ≤ x := by
      rw [← ge_point]
      exact hx (mem_range_self t)
    refine (R.display_le_iff C s a x).mpr ⟨(R.le_strip ..).trans (h a), fun i => ?_⟩
    refine le_trans ?_ (h (s i))
    exact R.strip_mono _ _ (C.mono (succ_le_index le_rfl))

theorem send_point [RankCC X] {a : ℝ} (ha : ∀ i, a ≤ s i) :
    R.send (C.point s) = R.display C s a :=
  (R.sends_bounded (C.finiteStep_point s).bounded).unique (R.sends_display C s ha)

end Prism

end OAI.NumberTheory.Langlands
