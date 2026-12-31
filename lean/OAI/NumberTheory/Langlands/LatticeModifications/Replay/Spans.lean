module

public import OAI.NumberTheory.Langlands.Recording.Layers.LayersBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Data.Finset.Max

/-! # Cut spans -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Recording
open scoped Ac

variable {E : Ac.{0}} [Abel E] {T : E} {L : Type} [Finite L] [LinearOrder L]

lemma prevSpan (l : L) : Set.Iio l = ∅ ∨ ∃ k, Set.Iio l = Set.Iic k := by
  by_cases h : (Set.Iio l).Nonempty
  · let s := (Set.Iio l).toFinite.toFinset
    have ne : s.Nonempty := by simpa [s]
    right; use s.max' ne
    exact le_antisymm
      (fun _ a => s.le_max' _ (by simpa [s]))
      (Set.Iic_subset_Iio.mpr (by simp [s]))
  · exact .inl (Set.not_nonempty_iff_eq_empty.mp h)

/-- Given increasing cuts,
obtain Layers. -/
lemma byCuts [OrderTop L] (f : Set L → Sb T)
    (mono : Monotone f) (emp : f ∅ = ⊥) (all : f Set.univ = ⊤) :
    ∃ P : Layers T L, P.Valid ∧
      (∀ l, P.span (Set.Iio l) = f (Set.Iio l)) ∧
      (∀ l, P.span (Set.Iic l) = f (Set.Iic l)) ∧ 
      ∀ l, P.source l = (f (Set.Iic l)).obj := by
  let K (l : L) := f (Set.Iic l)
  let V (l : L) := (K l).incl.pull (f (Set.Iio l))
  let P : Layers T L := ⟨fun l => (K l).obj, fun l => (V l).quot,
    fun l => (K l).incl, fun l => (V l).proj⟩


  have r (l) : (P.inc l).range = K l := (K l).range_incl
  have j (l) : P.span (Set.Iic l) = K l := by
    apply le_antisymm
    · rw [P.span_le]
      intro a ha
      rw [r]
      exact mono (Set.Iic_subset_Iic.mpr ha)
    · rw [←r]
      exact (P.span_le _ _).mp le_rfl l le_rfl
  have k (l) : P.span (Set.Iio l) = f (Set.Iio l) := by
    rcases prevSpan l with e|⟨a,e⟩
    · rw [e,P.span_empty,emp]
    · exact e.symm ▸ j a
  refine ⟨P,⟨?_, fun l => (V l).proj_epic, ?_⟩,k,j,fun _ => rfl⟩
  · simpa [K, all] using j ⊤
  · intro l; rw [k]; exact (V l).ker_proj.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
