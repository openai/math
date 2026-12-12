module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra

/-!
# Tape intertwining and layout

Constant matrices intertwining the power-series stations
intertwine the *exact* executions of the entire arithmetic tape.
Interface spaces may differ only by rectangular expansions or projections;
no losses or growth requirements.

Also `layout` manipulation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Matrix
open scoped Kronecker

variable {I J K X Y Z P Q R S : Type}

section Intertwine

variable [CommRing S]

section

variable {V W : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]
  [DecidableEq (V 0)] [DecidableEq (W 0)]
  (U : ∀ i, Matrix (W i) (V i) S)
  (A : ∀ i, Matrix (V (i+1)) (V i) S)
  (B : ∀ i, Matrix (W (i+1)) (W i) S)

lemma msteps_intertwine (n : ℕ)
    (h : ∀ i < n, U (i+1) * A i = B i * U i) :
    U n * msteps A n = msteps B n * U 0 := by
  induction n with
  | zero => rw [msteps, msteps, Matrix.mul_one, Matrix.one_mul]
  | succ n ih =>
    rw [msteps, msteps, ← Matrix.mul_assoc, h n (by omega), Matrix.mul_assoc,
      ih (fun _ hi => h _ (by omega)), ← Matrix.mul_assoc]

end

open PowerSeries (coeff C)

lemma conv_left_C [Fintype Y]
    (U : Matrix I Y S) (A : Matrix Y X (PowerSeries S)) (m n : ℕ) :
    conv m n (U.map C * A) = (1 ⊗ₖ U) * conv m n A := by
  rw [← conv_map_C, conv_mul_conv le_rfl]

lemma conv_right_C [Fintype X]
    (A : Matrix Y X (PowerSeries S)) (V : Matrix X J S) (m n : ℕ) :
    conv m n (A * V.map C) = conv m n A * (1 ⊗ₖ V) := by
  ext ⟨i,y⟩ ⟨j,v⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [conv, Matrix.mul_apply]
  · intro k _ h; simp [h]

lemma Tape.sandwich_intertwine [Fintype Y] [DecidableEq Y]
    [Fintype I] [DecidableEq I] [Fintype J] (t : Tape S) (m k : ℕ)
    (A : Matrix Y X (PowerSeries S)) (B : Matrix I J (PowerSeries S))
    (U : Matrix I Y S) (V : Matrix J X S)
    (h : U.map C * A = B * V.map C) :
    (1 ⊗ₖ U) * t.sandwich m k A = t.sandwich m k B * (1 ⊗ₖ V) := by
  unfold Tape.sandwich
  rw [Matrix.mul_assoc (_ ⊗ₖ _) _ (1 ⊗ₖ V), ← conv_right_C, ← h, conv_left_C]
  simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

lemma Tape.exec_intertwine {V W : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)]
    (t : Tape S) (m n : ℕ)
    (U : ∀ i, Matrix (W i) (V i) S)
    (A : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries S))
    (B : ∀ i, Matrix (W (i+1)) (W i) (PowerSeries S))
    (h : ∀ i < n, (U (i+1)).map C * A i = B i * (U i).map C) :
    (1 ⊗ₖ U n) * t.exec m n A = t.exec m n B * (1 ⊗ₖ U 0) := by
  refine msteps_intertwine (fun i => 1 ⊗ₖ U i) _ _ n fun i hi => ?_
  exact t.sandwich_intertwine _ _ _ _ _ _ (h i hi)

end Intertwine

/-! ## Layout -/

lemma layout_add [Add S] (A B : Matrix (I × X × P) (J × Y × Q) S) :
    layout (A + B) = layout A + layout B := rfl

lemma layout_sub [Sub S] (A B : Matrix (I × X × P) (J × Y × Q) S) :
    layout (A - B) = layout A - layout B := rfl

lemma layout_sum {ι : Type} [AddCommMonoid S] (s : Finset ι)
    (A : ι → Matrix (I × X × P) (J × Y × Q) S) :
    layout (∑ i ∈ s, A i) = ∑ i ∈ s, layout (A i) := by
  ext
  simp [layout_apply, Matrix.sum_apply]

lemma map_layout (f : S → R) (A : Matrix (I × X × P) (J × Y × Q) S) :
    (layout A).map f = layout (A.map f) := rfl

lemma layout_injective :
    Function.Injective (layout : Matrix (I × X × P) (J × Y × Q) S → _) :=
  (Matrix.reindex (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm).injective

variable [CommRing S]

/-- Intertwine the power-series stations by constant state maps. -/
lemma Tape.gate_intertwine {V W M : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (M i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (M i)]
    (t : Tape S) (m n : ℕ)
    (U : ∀ i, Matrix (W i) (V i) S)
    (A : Steps V M (PowerSeries S))
    (B : Steps W M (PowerSeries S))
    (h : ∀ i < n, ((U (i+1)).map PowerSeries.C ⊗ₖ 1) * A i =
      B i * ((U i).map PowerSeries.C ⊗ₖ 1)) :
    ((1 ⊗ₖ U n) ⊗ₖ 1) * t.gate m n A = t.gate m n B * ((1 ⊗ₖ U 0) ⊗ₖ 1) := by
  rw [← layout_tensor, ← layout_tensor, Tape.gate, Tape.gate, ← layout_mul, ← layout_mul]
  refine congrArg layout <| t.exec_intertwine m n
    (V := fun i => V i × M i) (W := fun i => W i × M i)
    (fun i => U i ⊗ₖ 1) A B (fun i hi => ?_)
  rw [map_tensor, map_tensor]
  simpa using h i hi


end OAI.NumberTheory.Transcendence.MumfordTate.L
