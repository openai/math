module

public import OAI.NumberTheory.Langlands.MosaicEuler
public import OAI.NumberTheory.Langlands.LatticeModifications.Matrix
import Mathlib.Tactic.FieldSimp

/-!
# Mosaic localization and self-pairing

Spec of the insertion correspondence (geometrically given by the flags),
and calculation of the composite with its transpose.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open AG Step

variable {n : ℕ} {E : Type} {w : List (Step n E)}

lemma wordDim_eq (a : Mosaic w) : wordDim w = 2 * a.dim := by
  rw [wordDim_eq_sum, a.dim_twice]

/-- Self-pairing constant. -/
def selfScalar (a : Mosaic w) : ℚ := (-1) ^ a.dim * Nat.card a.Levels

lemma selfScalar_ne (a : Mosaic w) : a.selfScalar ≠ 0 := by
  have := a.nonempty_levels
  exact mul_ne_zero (by simp) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
variable [BM (Space k)] [Biv (Space k)] [CorrMatrix p k n E]

structure IsInsertion (a : Mosaic w) (α : Corr p k [] w) : Prop where
  degree : α.HasDegree (-(a.dim : ℤ))
  loc (l : a.Levels) (i) :
    Corr.loc α (a.idxs l) i = Fix.total (Fix.z ℚ) (a.idxs l) / a.euler (Fix.z ℚ) l
  loc_zero {j} (h : j ∉ Set.range a.idxs) (i) : Corr.loc α j i = 0

variable {a : Mosaic w} {α : Corr p k [] w}

variable [ChainOrientation p k n E] [CorrMatrixLaws p k n E]

lemma IsInsertion.unique {β : Corr p k [] w} (ha : a.IsInsertion α)
    (hb : a.IsInsertion β) : α = β := by
  apply CorrMatrixLaws.inj ha.degree hb.degree
  ext j i
  by_cases h : j ∈ Set.range a.idxs
  · obtain ⟨l, rfl⟩ := h
    rw [ha.loc, hb.loc]
  · rw [ha.loc_zero h, hb.loc_zero h]

lemma IsInsertion.loc_transpose (ha : a.IsInsertion α) (l : a.Levels) (i) :
    Corr.loc (Corr.transpose α) i (a.idxs l) = 1 / a.euler (Fix.z ℚ) l := by
  rw [Corr.loc_transpose ha.degree, ha.loc, Fix.total_nil, mul_one, div_right_comm,
    div_self (Fix.total_ne_zero (Fix.z_injective _) _)]

private lemma IsInsertion.trace (ha : a.IsInsertion α) (i i') :
    (∑ j, Corr.loc (Corr.transpose α) i j * Corr.loc α j i') = a.selfScalar := by
  classical
  have h (l : a.Levels) :
      Corr.loc (Corr.transpose α) i (a.idxs l) * Corr.loc α (a.idxs l) i' =
        (-1) ^ a.dim := by
    rw [ha.loc_transpose, ha.loc, a.total_idxs]
    have := a.euler_ne (Fix.z_injective ℚ) l
    field_simp
  let e := Function.Embedding.mk _ a.idxs_injective
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  · simp [e, h, selfScalar, Nat.card_eq_fintype_card, mul_comm]
  · intro j _ hj
    have : j ∉ Set.range a.idxs := by
      rintro ⟨l, rfl⟩
      exact hj (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)
    rw [ha.loc_zero this, mul_zero]

variable [ChainOrientationLaws p k n E] [PairProper p k n E]

omit [CorrMatrixLaws p k n E] in
lemma IsInsertion.transpose_degree (ha : a.IsInsertion α) :
    (Corr.transpose α).HasDegree (a.dim : ℤ) := by
  convert Corr.transpose_degree ha.degree using 1
  rw [wordDim_nil, a.wordDim_eq]
  omega

theorem IsInsertion.self_pair (ha : a.IsInsertion α) :
    Corr.thenCorr α (Corr.transpose α) =
      a.selfScalar • Corr.id p k ([] : List (Step n E)) := by
  have hg := Corr.thenCorr_degree ha.degree ha.transpose_degree
  rw [neg_add_cancel] at hg
  apply CorrMatrixLaws.inj hg
  · exact (Op.graded _ _).smul_mem _ Corr.id_degree
  · ext i i'
    rw [Corr.loc_thenCorr ha.degree ha.transpose_degree, Matrix.mul_apply, ha.trace,
      map_smul, Corr.loc_id, Matrix.smul_apply,
      show i' = i by funext j; exact Fin.elim0 j, Matrix.one_apply_eq,
      Rat.smul_def, mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
