module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Residues for box slopes

Elementary version of infinitude of residue field in an algebraically
closed ultrametric field.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open Polynomial Finset IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

/-- Avoid finitely many residue classes in the closed unit ball. -/
lemma exists_fresh_residue (s : Finset K) (h : ∀ x ∈ s, ‖x‖ ≤ 1) :
    ∃ y : K, ‖y‖ = 1 ∧ ∀ x ∈ s, ‖y - x‖ = 1 := by
  classical
  let t := insert 0 s
  have h0 : 0 ∈ t := mem_insert_self ..
  have ht : ∀ x ∈ t, ‖x‖₊ ≤ 1 := by
    simp only [t, forall_mem_insert]
    exact ⟨by simp, fun x hx => h x hx⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root ((∏ x ∈ t, (X - C x)) - C 1) (by
    apply ne_of_gt
    rw [← natDegree_pos_iff_degree_pos, natDegree_sub_C,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [card_pos]
    exact ⟨_, h0⟩)
  have he : ∏ x ∈ t, ‖y - x‖₊ = 1 := by
    simp [IsRoot, eval_prod, sub_eq_zero] at hy
    rw [← nnnorm_prod, hy, nnnorm_one]
  have heach : ∀ x ∈ t, ‖y - x‖₊ = 1 := by
    rcases le_or_gt ‖y‖₊ 1 with hle | hgt
    · refine (prod_eq_one_iff_of_le_one ?_).mp he
      intro x hx
      rw [sub_eq_add_neg]
      exact (nnnorm_add_le_max ..).trans (max_le hle (by rw [nnnorm_neg]; exact ht x hx))
    · refine (prod_eq_one_iff_of_one_le ?_).mp he
      intro x hx
      have u := nnnorm_add_le_max (y-x) x
      rw [sub_add_cancel] at u
      exact ((lt_max_iff.mp (hgt.trans_le u)).resolve_right (ht x hx).not_gt).le
  have each (x) (hx : x ∈ t) : ‖y - x‖ = 1 :=
    congrArg (fun z : NNReal => (z : ℝ)) (heach x hx)
  exact ⟨y, by simpa using each 0 h0, fun x hx => each x (mem_insert_of_mem hx)⟩

variable (K)

/-- An infinite sequence of distinct nonzero residues. -/
lemma exists_residues :
    ∃ u : ℕ → K, (∀ i, ‖u i‖ = 1) ∧ Pairwise (fun i j => ‖u i - u j‖ = 1) := by
  obtain ⟨u, hu, he⟩ := exists_seq_of_forall_finset_exists
    (fun x : K => ‖x‖ = 1) (fun x y => ‖y - x‖ = 1)
    (fun s h => exists_fresh_residue s fun x hx => (h x hx).le)
  refine ⟨u, hu, ?_⟩
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · rw [norm_sub_rev, he _ _ h]
  · exact he _ _ h

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
