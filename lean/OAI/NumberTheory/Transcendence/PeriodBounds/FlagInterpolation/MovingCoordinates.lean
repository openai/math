module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.VariableExponents

/-!
# Moving coordinates

 Compare Firefly.Dial and IteratedPeriods K.Light.
Adapted code. Here direct half-weight dial with signed weights,
plus sign convention closer to *Arithmetic estimates*; we express its entries as
Firefly shades.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix

variable {Ω I J L : Type*} {u : Ultrafilter Ω} (K : LogScale u)
  (w : I → ℤ) (v : J → ℤ)

lemma weighted_iff {R : Type*} [Zero R] (M : Matrix J I R) :
    Weighted w v M ↔ ∀ ⦃i j⦄, w j < v i → M i j = 0 := by
  simp only [Weighted, ShiftGE, Pi.neg_apply, sub_neg, neg_lt_neg_iff]

variable [DecidableEq I]

lemma realD_unit [Fintype I] (k : ℝ) : IsUnit (realD k w) := by
  rw [isUnit_iff_isUnit_det, realD, det_diagonal]
  simp [Finset.prod_eq_zero_iff]

lemma flicker_diagonal {R : Type*} [Zero R] (d : Ω → I → R) :
    matrixGerm u (fun ω => diagonal (d ω)) = diagonal (fuseVec u d) := by
  ext i j
  simp only [matrixGerm_apply, diagonal_apply]
  by_cases h : i = j
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]; rfl

lemma tilt_diag :
    tilt K w = diagonal (fun i => K.log.shade (w i / 2)) := by
  unfold tilt realD
  simp only [neg_div, flicker_diagonal]
  rfl

lemma all_diagonal {A : Type*} [SeminormedAddCommGroup A] {q : Regime}
    {d : I → UltraGerm u A} (h : ∀ i, K.Good q (d i)) : K.All q (diagonal d) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact h i
  · exact K.good_zero

lemma mild_tilt : K.log.All .mild (tilt K w) := by
  rw [tilt_diag]; exact all_diagonal _ fun _ => K.log.mild_shade _

lemma tilt_zero : tilt K (0 : I → ℤ) = 1 := by simp [tilt_diag, LogScale.shade_zero]

lemma tilt_sum [DecidableEq J] :
    tilt K (Sum.elim w v) = fromBlocks (tilt K w) 0 0 (tilt K v) := by
  simp only [tilt_diag]
  ext (i|i) (j|j) <;> simp [diagonal_apply]

variable [Fintype I]

lemma tilt_neg_mul : tilt K (-w) * tilt K w = 1 := by
  simp [tilt_diag, neg_div, LogScale.shade_neg_mul]

lemma tilt_inv : (tilt K w)⁻¹ = tilt K (-w) :=
  inv_eq_left_inv (tilt_neg_mul K w)

lemma tilt_unit : IsUnit (tilt K w) := isUnit_iff_exists_inv'.mpr ⟨_, tilt_neg_mul K w⟩

lemma mild_tilt_inv : K.log.All .mild (tilt K w)⁻¹ := by
  rw [tilt_inv]; exact mild_tilt _ _

lemma tilt_det : IsUnit (tilt K w).det := (isUnit_iff_isUnit_det _).mp (tilt_unit K w)

lemma turn_one : turn K w w 1 = 1 := by
  rw [turn, Matrix.mul_one, nonsing_inv_mul _ (tilt_det ..)]

variable [Fintype J] [DecidableEq J]

lemma turn_apply (M : Matrix J I (UltraGerm u ℂ)) (i j) :
    turn K w v M i j = K.log.shade (((w j:ℝ) - v i)/2) * M i j := by
  rw [turn, tilt_inv, tilt_diag, tilt_diag, mul_diagonal, diagonal_mul]
  rw [sub_eq_add_neg, add_div, LogScale.shade_add, Pi.neg_apply, Int.cast_neg]
  ac_rfl

lemma turn_zero : turn K w v 0 = 0 := by simp [turn]

lemma turn_neg (M : Matrix J I (UltraGerm u ℂ)) :
    turn K w v (-M) = -turn K w v M := by simp [turn]

lemma turn_add (M N : Matrix J I (UltraGerm u ℂ)) :
    turn K w v (M + N) = turn K w v M + turn K w v N := by
  simp [turn, Matrix.mul_add, Matrix.add_mul]

lemma turn_mul [Fintype L] [DecidableEq L] (z : L → ℤ)
    (M : Matrix J L (UltraGerm u ℂ)) (N : Matrix L I (UltraGerm u ℂ)) :
    turn K w v (M * N) = turn K z v M * turn K w z N := by
  simp only [turn, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (tilt_det ..)]

lemma undo_turn (M : Matrix J I (UltraGerm u ℂ)) :
    turn K (-w) (-v) (turn K w v M) = M := by
  rw [turn, turn, tilt_inv K (-v), neg_neg, ← tilt_inv K w]
  simp only [Matrix.mul_assoc, mul_nonsing_inv _ (tilt_det ..), Matrix.mul_one,
    mul_nonsing_inv_cancel_left _ _ (tilt_det ..)]

lemma turn_sub {M : Matrix J I (UltraGerm u ℂ)}
    (h : K.log.All .sub M) (hw : Weighted w v M) :
    K.log.All .sub (turn K w v M) := by
  intro i j
  rw [turn_apply]
  rcases lt_trichotomy (w j) (v i) with lt|eq|gt
  · rw [(weighted_iff ..).mp hw lt, mul_zero]
    exact K.log.good_zero
  · rw [eq, sub_self, zero_div, LogScale.shade_zero, one_mul]
    exact h i j
  · exact (K.log.low_shade (half_pos (sub_pos.mpr (Int.cast_lt.mpr gt)))).toSub.mul (h i j)

variable {K} {w v} {ξ : Splits} {r : Fin 3}

lemma Thin.change (hr : r ≠ 2) {M : Matrix J I (UltraGerm u ℂ)} (h : Thin K ξ r M)
    (w : I → ℤ) (v : J → ℤ) :
    Thin K ξ r (turn K w v M) :=
  ((of_mild hr (mild_tilt_inv K v)).mul h).mul (of_mild hr (mild_tilt K w))

lemma thin_turn (hr : r ≠ 2) {M : Matrix J I (UltraGerm u ℂ)} :
    Thin K ξ r (turn K w v M) ↔ Thin K ξ r M :=
  ⟨fun h => by simpa only [undo_turn] using h.change hr (-w) (-v), fun h => h.change hr w v⟩

lemma feasible_iff (hr : r ≠ 2) {M : Matrix I I (UltraGerm u ℂ)} :
    Feasible K ξ r w M ↔ Thin K ξ r M ∧ Thin K ξ r M⁻¹ := by
  simpa only [Feasible, turn, tilt_zero, inv_one, Matrix.one_mul, Matrix.mul_one] using
    (and_congr
      (thin_turn (K := K) (ξ := ξ) (w := 0) (v := w) (M := M) hr)
      (thin_turn (K := K) (ξ := ξ) (w := w) (v := 0) (M := M⁻¹) hr))

lemma Pack.Arrow.turned {X : Pack u I} {Y : Pack u J}
    {M : Matrix J I (UltraGerm u ℤ)} (h : Arrow K X Y M) :
    K.log.All .sub (turn K X.wt Y.wt (M.map (glow u))) :=
  turn_sub _ _ _ h.small.glow (h.weight.map' _ (map_zero _))

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
