module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Spec

/-!
# Validity of reactor queries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open ED ED.Code Matrix
open scoped Ac

variable {d I J : Type} [Fintype d]
variable (c : Config I J) (B : Mat) (L : Keys d) (T : Tilt d)

lemma toll_zero : toll L 0 = 0 := by simp [toll]

lemma deg_toll (p) : deg (toll L T) p = deg T (p ᵥ* L) := by
  simpa only [toll, transpose_transpose, mulVec_transpose] using deg_pull T Lᵀ p

lemma plus_actual (j i) :
    (plusQuery c B L j i).actual T = ((c.pos j).left (B + toll L T) 0 (mp L)).d := by
  simp [plusQuery, Query.actual, Batch.left, deg_toll]

lemma minus_actual [Fintype J] (k i) :
    (minusQuery c B L k i).actual T = ((c.neg k).right (B + toll L T) 0 (mp L)).d := by
  simp [minusQuery, Query.actual, Batch.right_d, deg_toll, add_assoc]

variable [Fintype I] [Fintype J] [Division] [TorsionData] [Phases]
variable {c B L T}

private lemma dir_ne {b : Batch I J} (h : b.OK B) : b.dir ≠ 0 := by
  intro e
  have := h.positive
  simp [e, deg] at this

lemma plus_good (full : Full L) (ok : c.OK (B + toll L T)) (j i) :
    (plusQuery c B L j i).Good T := by
  have h := ok.pos j
  refine ⟨fun e ↦ dir_ne h (full _ e), h.panel.distinct, ?_, ?_⟩
  · rw [plus_actual]
    exact (h.left_good ..).1
  · rw [plus_actual]
    exact (h.left_good ..).2

lemma minus_good (full : Full L) (ok : c.OK (B + toll L T)) (j i) :
    (minusQuery c B L j i).Good T := by
  have h := ok.neg j
  refine ⟨fun e ↦ dir_ne h (full _ e), h.panel.distinct, ?_, ?_⟩
  · rw [minus_actual]
    exact (h.right_good ..).1
  · rw [minus_actual]
    exact (h.right_good ..).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
