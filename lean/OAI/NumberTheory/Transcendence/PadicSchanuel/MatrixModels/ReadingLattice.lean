module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.SubmoduleReading
import Mathlib.GroupTheory.Index

/-!
# Lattice operations on measured submodules

At a fixed nonnegative level, submodule measurements preserve order, meets and joins.
Images and preimages agree with state transport along the corresponding matrices.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth

open LimitState
open scoped Alphabet

variable {ι : Type} {B : ScaledFamily ι} {b : ι → ℕ} {L : ℕ}
variable {I J H K : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype K]

omit [Fintype I] in
lemma lift_columns_sup {A : Type} [CommRing A]
    {M : Matrix I J A} {N : Matrix I H A} {N' : Matrix I K A}
    (h : LinearMap.range M.mulVecLin ≤ LinearMap.range N.mulVecLin ⊔
      LinearMap.range N'.mulVecLin) :
    ∃ u : Matrix H J A, ∃ v : Matrix K J A, N * u + N' * v = M := by
  rw [range_mulVecLin, Submodule.span_le] at h
  have hx (j) : ∃ x y, (N *ᵥ x) + (N' *ᵥ y) = M.col j := by
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.mp (h ⟨j, rfl⟩)
    exact ⟨x, y, e⟩
  choose x y he using hx
  exact ⟨(of x)ᵀ, (of y)ᵀ, Matrix.ext fun i j ↦ congrFun (he j) i⟩

variable [Fact L.Prime] {t : ℝ}

namespace CompatibleRadixScale

section

variable [StateSpace.Facts] (w : CompatibleRadixScale B.toScale b)
include w

lemma maps_approximateAction_of_range_le_sup
    {M : ∀ i, Matrix I J (R L (b i))}
    {N : ∀ i, Matrix I H (R L (b i))} {N' : ∀ i, Matrix I K (R L (b i))}
    (h : ∀ᶠ i in B.U, LinearMap.range (M i).mulVecLin ≤
      LinearMap.range (N i).mulVecLin ⊔ LinearMap.range (N' i).mulVecLin)
    {x : Register B b I} (hx : MapsByApproximateAction N (anchor B _ t) x) (hx' : MapsByApproximateAction N' (anchor B _ t) x) :
    MapsByApproximateAction M (anchor B _ t) x := by
  obtain ⟨u, hu⟩ := eventually_iff_exists_mem.mp (h.mono fun _ hi ↦ lift_columns_sup hi)
  choose! f g e using hu.2
  have hf := hx.mul w (w.maps_approximateAction_of_bounds f le_rfl le_rfl)
  have hg := hx'.mul w (w.maps_approximateAction_of_bounds g le_rfl le_rfl)
  exact (hf.add w hg).congr (eventually_iff_exists_mem.mpr ⟨u, hu.1, e⟩)

lemma matrixImage_anchor_le
    {M : ∀ i, Matrix I J (R L (b i))}
    {N : ∀ i, Matrix I H (R L (b i))}
    (h : ∀ᶠ i in B.U, LinearMap.range (M i).mulVecLin ≤ LinearMap.range (N i).mulVecLin)
    (l t : ℝ) :
    matrixImage M l (anchor B _ t) ≤ matrixImage N l (anchor B _ t) :=
  (w.maps_approximateAction_of_range_le_sup (h.mono (fun _ hi ↦ hi.trans le_sup_left))
    (w.maps_approximateAction_matrixImage N _ _) (w.maps_approximateAction_matrixImage N _ _)).matrixImage_le (le_back (w.quasi_approximateAction _) _ _)

variable [HasSubmoduleCharts]

lemma reading_eq_matrixImage
    (P : ∀ i, Port L (b i) I) (M : ∀ i, Matrix I J (R L (b i)))
    (h : ∀ᶠ i in B.U, LinearMap.range (M i).mulVecLin = P i) (ht : 0 ≤ t) :
    reading B P t = matrixImage M 0 (anchor B _ t) := by
  rw [w.reading_eq_gen _ ht]
  apply le_antisymm <;> apply w.matrixImage_anchor_le <;> filter_upwards [h] with i hi
  all_goals rw [range_portGen, hi]

lemma reading_range (M : ∀ i, Matrix I J (R L (b i))) (ht : 0 ≤ t) :
    reading B (fun i ↦ LinearMap.range (M i).mulVecLin) t = matrixImage M 0 (anchor B _ t) :=
  w.reading_eq_matrixImage _ M (.of_forall fun _ ↦ rfl) ht

lemma reading_mono {P Q : ∀ i, Port L (b i) I} (ht : 0 ≤ t)
    (h : ∀ᶠ i in B.U, P i ≤ Q i) :
    reading B P t ≤ reading B Q t := by
  rw [w.reading_eq_gen _ ht, w.reading_eq_gen _ ht]
  exact w.matrixImage_anchor_le (by simpa only [range_portGen]) _ _

lemma reading_congr {P Q : ∀ i, Port L (b i) I} (ht : 0 ≤ t)
    (h : ∀ᶠ i in B.U, P i = Q i) :
    reading B P t = reading B Q t :=
  le_antisymm (w.reading_mono ht (h.mono fun _ e ↦ e.le))
    (w.reading_mono ht (h.mono fun _ e ↦ e.ge))

variable (L I) in
lemma reading_bot (ht : 0 ≤ t) :
    reading B (fun i ↦ (⊥ : Port L (b i) I)) t = anchor B _ 0 := by
  apply le_antisymm _ (w.reading_band _ ht).lower
  rw [w.reading_eq_matrixImage _ (fun _ ↦ (0 : Matrix I I _))
    (.of_forall fun _ ↦ by rw [mulVecLin_zero, LinearMap.range_zero]) ht]
  exact (MapsByApproximateAction.zero L _ _).matrixImage_le le_rfl

variable (L I) in
lemma reading_top (ht : 0 ≤ t) :
    reading B (fun i ↦ (⊤ : Port L (b i) I)) t = anchor B _ t := by
  classical
  rw [w.reading_eq_matrixImage _ (fun _ ↦ (1 : Matrix I I _))
    (.of_forall fun _ ↦ by rw [mulVecLin_one, LinearMap.range_id]) ht]
  exact w.matrixImage_one L (anchor_mono ht)

lemma reading_sup (P Q : ∀ i, Port L (b i) I) (ht : 0 ≤ t) :
    reading B (fun i ↦ P i ⊔ Q i) t = reading B P t ⊔ reading B Q t := by
  apply le_antisymm _
    (sup_le (w.reading_mono ht (.of_forall fun _ ↦ le_sup_left))
      (w.reading_mono ht (.of_forall fun _ ↦ le_sup_right)))
  rw [w.reading_eq_gen _ ht]
  apply MapsByApproximateAction.matrixImage_le _ ((w.reading_band P ht).lower.trans le_sup_left)
  rw [w.reading_eq_gen P ht, w.reading_eq_gen Q ht]
  exact w.maps_approximateAction_of_range_le_sup
    (.of_forall fun i ↦ by rw [range_portGen, range_portGen, range_portGen])
    ((w.maps_approximateAction_matrixImage _ _ _).weaken le_rfl le_sup_left)
    ((w.maps_approximateAction_matrixImage _ _ _).weaken le_rfl le_sup_right)

lemma matrixImage_reading (M : ∀ i, Matrix I J (R L (b i)))
    (P : ∀ i, Port L (b i) J) (ht : 0 ≤ t) :
    matrixImage M 0 (reading B P t) =
      reading B (fun i ↦ (P i).map (M i).mulVecLin) t := by
  rw [w.reading_eq_gen P ht, ← w.matrixImage_mul]
  refine (w.reading_eq_matrixImage _ _ (.of_forall fun i ↦ ?_) ht).symm
  rw [mulVecLin_mul, LinearMap.range_comp, range_portGen]

lemma maps_approximateAction_reading (M : ∀ i, Matrix I J (R L (b i)))
    {P : ∀ i, Port L (b i) J} {Q : ∀ i, Port L (b i) I}
    (h : ∀ᶠ i in B.U, (P i).map (M i).mulVecLin ≤ Q i) (ht : 0 ≤ t) :
    MapsByApproximateAction M (reading B P t) (reading B Q t) := by
  rw [← w.matrixImage_le (w.reading_band Q ht).lower, w.matrixImage_reading M P ht]
  exact w.reading_mono ht h

lemma relabel_reading [DecidableEq I] [HasMatrixPermutationModels]
    (g : ∀ i, GL I (R L (b i))) (P : ∀ i, Port L (b i) I) (ht : 0 ≤ t) :
    relabel (fun i ↦ fly (g i)) (reading B P t) =
      reading B (fun i ↦ (P i).map (g i).val.mulVecLin) t := by
  rw [w.relabel_fly_eq_matrixImage _ (w.reading_band _ ht).lower, w.matrixImage_reading _ _ ht]

end
end CompatibleRadixScale

/-! ## Cardinality -/

section

variable {A X Y : Type*} [Ring A] [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y]

private lemma rel_card (P Q : Submodule A X) :
    Nat.card ↥(P ⊓ Q) * P.toAddSubgroup.relIndex Q.toAddSubgroup = Nat.card Q := by
  have h := AddSubgroup.relIndex_mul_relIndex ⊥
    (P.toAddSubgroup ⊓ Q.toAddSubgroup) Q.toAddSubgroup bot_le inf_le_right
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_bot_left] at h
  exact h

lemma card_modular (P Q : Submodule A X) :
    Nat.card ↥(P ⊓ Q) * Nat.card ↥(P ⊔ Q) = Nat.card P * Nat.card Q := by
  have h := rel_card P (P ⊔ Q)
  rw [inf_eq_left.mpr le_sup_left, Submodule.sup_toAddSubgroup,
    AddSubgroup.relIndex_sup_left] at h
  rw [← h, mul_left_comm, rel_card]

lemma card_transfer (f : X →ₗ[A] Y) (P : Submodule A X) (Q : Submodule A Y) :
    Nat.card ↥(P ⊓ Q.comap f) * Nat.card (P.map f) =
      Nat.card P * Nat.card ↥(P.map f ⊓ Q) := by
  have e : (Q.comap f).toAddSubgroup.relIndex P.toAddSubgroup =
      Q.toAddSubgroup.relIndex (P.map f).toAddSubgroup :=
    AddSubgroup.relIndex_comap Q.toAddSubgroup f.toAddMonoidHom P.toAddSubgroup
  rw [inf_comm P, inf_comm (P.map f), ← rel_card Q (P.map f), ← rel_card (Q.comap f) P, e]
  ac_rfl

end

private lemma log_pair {X Y X' Y' : Type} [Finite X] [Finite Y] [Finite X'] [Finite Y']
    [Nonempty X] [Nonempty Y] [Nonempty X'] [Nonempty Y']
    (h : Nat.card X * Nat.card Y = Nat.card X' * Nat.card Y') :
    2 * Real.log (Nat.card X) + 2 * Real.log (Nat.card Y) =
      2 * Real.log (Nat.card X') + 2 * Real.log (Nat.card Y') := by
  rw [← mul_add, ← Real.log_mul, ← mul_add, ← Real.log_mul,
    ← Nat.cast_mul, ← Nat.cast_mul, h] <;>
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

lemma volumeHt_modular (s : Scale ι) (P Q : ∀ i, Port L (b i) I) :
    volumeHt s (fun i ↦ P i ⊓ Q i) + volumeHt s (fun i ↦ P i ⊔ Q i) =
      volumeHt s P + volumeHt s Q := by
  unfold volumeHt
  rw [← Scale.eval_add, ← Scale.eval_add]
  exact s.eval_congr (.of_forall fun i ↦ log_pair (card_modular _ _))

lemma volumeHt_transfer (s : Scale ι)
    (f : ∀ i, Wire L (b i) I →ₗ[R L (b i)] Wire L (b i) J)
    (P : ∀ i, Port L (b i) I) (Q : ∀ i, Port L (b i) J) :
    volumeHt s (fun i ↦ P i ⊓ (Q i).comap (f i)) +
        volumeHt s (fun i ↦ (P i).map (f i)) =
      volumeHt s P + volumeHt s (fun i ↦ (P i).map (f i) ⊓ Q i) := by
  unfold volumeHt
  rw [← Scale.eval_add, ← Scale.eval_add]
  exact s.eval_congr (.of_forall fun i ↦ log_pair (card_transfer _ _ _))

namespace CompatibleRadixScale

variable [StateSpace.Facts] (w : CompatibleRadixScale B.toScale b)
include w

lemma v_transfer (M : ∀ i, Matrix J I (R L (b i)))
    {x : Register B b I} {y : Register B b J} {l u : ℝ}
    (hx : x ≤ anchor B _ u) (hy : anchor B _ l ≤ y) :
    (x ⊓ matrixPreimage M u y).length + (matrixImage M l x).length =
      x.length + (matrixImage M l x ⊓ y).length := by
  rw [length_inf, length_inf]
  unfold matrixPreimage matrixImage
  rw [← defect_via_forward (w.quasi_approximateAction _) _ hx, ← defect_via_back (w.quasi_approximateAction _) hy]
  abel

variable [HasSubmoduleCharts]

lemma reading_inf (P Q : ∀ i, Port L (b i) I) (ht : 0 ≤ t) :
    reading B (fun i ↦ P i ⊓ Q i) t = reading B P t ⊓ reading B Q t := by
  apply LimitState.eq_of_length_le
  · exact le_inf (w.reading_mono ht (.of_forall fun _ ↦ inf_le_left))
      (w.reading_mono ht (.of_forall fun _ ↦ inf_le_right))
  · apply le_of_eq
    apply add_right_cancel (b := (reading B P t ⊔ reading B Q t).length)
    rw [LimitState.valuation, ← w.reading_sup P Q ht]
    simp_rw [w.length_reading, ← mul_add]
    rw [volumeHt_modular]

lemma matrixPreimage_reading (M : ∀ i, Matrix J I (R L (b i)))
    (Q : ∀ i, Port L (b i) J) (ht : 0 ≤ t) :
    matrixPreimage M t (reading B Q t) =
      reading B (fun i ↦ (Q i).comap (M i).mulVecLin) t := by
  symm
  apply LimitState.eq_of_length_le
  · rw [w.le_matrixPreimage (w.reading_band _ ht).upper]
    exact w.maps_approximateAction_reading _ (.of_forall fun _ ↦ Submodule.map_comap_le _ _) ht
  · let P : ∀ i, Port L (b i) I := fun _ ↦ ⊤
    have le : matrixPreimage M t (reading B Q t) ≤ reading B P t :=
      ((w.band_matrixPreimage M (w.reading_band Q ht)).upper).trans_eq (w.reading_top _ _ ht).symm
    apply le_of_eq
    apply add_right_cancel (b := (matrixImage M 0 (reading B P t)).length)
    rw [← inf_eq_right.mpr le,
      w.v_transfer _ (w.reading_band P ht).upper (w.reading_band Q ht).lower,
      w.matrixImage_reading _ _ ht, ← w.reading_inf _ _ ht]
    simp_rw [w.length_reading, ← mul_add]
    rw [← volumeHt_transfer B.toScale (fun i ↦ (M i).mulVecLin) P Q]
    simp only [P, top_inf_eq]

end CompatibleRadixScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
