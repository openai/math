module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Edge
public import Mathlib.Data.Fintype.Prod

/-!
# Panel slice coordinates

An affine chart of a panel is parametrized by block-upper unipotent
changes of basis before crossing the edge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step
open Gauge (matrix)

variable {n : ℕ} {E R S : Type} (s : Step n E)

abbrev UpperIdx := {i // s.High s.factor i} × {j // ¬ s.High s.factor j}

lemma card_upperIdx : Fintype.card s.UpperIdx = s.dim := by
  let I := {i : Fin n // i.val < s.rank}
  have hc : Fintype.card I = s.rank := by
    let e : I ≃ Fin s.rank :=
      { toFun := fun i => ⟨i.val.val, i.property⟩
        invFun := fun i => ⟨i.castLE s.rank_le, i.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  unfold UpperIdx
  rw [Fintype.card_prod, dim]
  cases d : s.down with
  | false =>
    have he : {j // ¬ s.High s.factor j} ≃ I :=
      .subtypeEquivRight (fun i => by simp [High, d])
    have he' : {i // s.High s.factor i} ≃ {i : Fin n // ¬ i.val < s.rank} :=
      .subtypeEquivRight (fun i => by simp [High, d])
    rw [Fintype.card_congr he, hc, Fintype.card_congr he', Fintype.card_subtype_compl,
      hc, Fintype.card_fin, Nat.mul_comm]
  | true =>
    have he : {i // s.High s.factor i} ≃ I :=
      .subtypeEquivRight (fun i => by simp [High, d])
    rw [Fintype.card_subtype_compl, Fintype.card_congr he, hc, Fintype.card_fin]

/-- Strictly upper block. -/
def off [Zero R] (f : s.UpperIdx → R) : MatFamily n E R :=
  fun e => Matrix.of fun i j =>
    if h : s.High e i ∧ ¬ s.High e j then
      have h' : s.High s.factor i ∧ ¬ s.High s.factor j :=
        s.factor_of_mixed h.1 h.2 ▸ h
      f (⟨i, h'.1⟩, ⟨j, h'.2⟩)
    else 0

variable [CommRing R] [CommRing S] (f g : s.UpperIdx → R)

lemma off_apply (i : s.UpperIdx) :
    s.off f s.factor i.1 i.2 = f i := by
  simp [off, i.1.property, i.2.property]

lemma off_zero : s.off (0 : s.UpperIdx → R) = 0 := by
  ext e i j
  simp [off]

lemma off_add : s.off (f + g) = s.off f + s.off g := by
  ext e i j
  simp only [Pi.add_apply, Matrix.add_apply, off, Matrix.of_apply]
  split <;> simp

lemma map_off (φ : R →+* S) : MatFamily.map φ (s.off f) = s.off (fun i => φ (f i)) := by
  ext e i j
  simp only [MatFamily.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    off, Matrix.of_apply]
  split <;> simp

lemma off_mul_off : s.off f * s.off g = 0 := by
  ext e i j
  simp only [Pi.mul_apply, Matrix.mul_apply, Pi.zero_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : s.High e k <;> simp [off, h]

lemma one_add_off_mul : (1 + s.off f) * (1 + s.off g) = 1 + s.off (f + g) := by
  rw [mul_add, mul_one, add_mul, off_mul_off, add_zero, one_mul, add_assoc, off_add]

/-- Upper unipotent. -/
def upper (f : s.UpperIdx → R) : Gauge n E R :=
  Gauge.ofMatrix (1 + s.off f) (1 + s.off (-f))
    (by rw [one_add_off_mul, add_neg_cancel, off_zero, add_zero])
    (by rw [one_add_off_mul, neg_add_cancel, off_zero, add_zero])

lemma matrix_upper : matrix (s.upper f) = 1 + s.off f := rfl

lemma upper_zero : s.upper (0 : s.UpperIdx → R) = 1 :=
  Gauge.matrix_injective (by rw [matrix_upper, off_zero, add_zero, map_one])

lemma upper_add : s.upper (f + g) = s.upper f * s.upper g :=
  Gauge.matrix_injective (one_add_off_mul s f g).symm

lemma upper_neg : s.upper (-f) = (s.upper f)⁻¹ :=
  Gauge.matrix_injective rfl

lemma map_upper (φ : R →+* S) :
    Gauge.map φ (s.upper f) = s.upper (fun i => φ (f i)) :=
  Gauge.matrix_injective (by
    rw [Gauge.matrix_map, matrix_upper, matrix_upper, map_add, map_one, map_off])

lemma upper_entry (i : s.UpperIdx) :
    matrix (s.upper f) s.factor i.1 i.2 = f i := by
  have h : i.1.val ≠ i.2.val :=
    fun he => i.2.property (he ▸ i.1.property)
  rw [matrix_upper, Pi.add_apply, Matrix.add_apply, Pi.one_apply, Matrix.one_apply,
    ite_eq_right h, zero_add, off_apply]

lemma upper_injective : Function.Injective (s.upper (R := R)) := by
  intro f g h
  ext i
  rw [← upper_entry s f i, ← upper_entry s g i, h]

lemma across_upper (t : R) :
    s.Across t (matrix (s.upper (t • f))) (matrix (s.upper f)) := by
  rw [matrix_upper, matrix_upper, across_iff_entries]
  intro e i j
  by_cases h : s.High e i ∧ ¬ s.High e j
  · have ne : i ≠ j := fun he => h.2 (he ▸ h.1)
    simp [off, h.1, h.2, ne, mul_comm]
  · by_cases he : i = j
    · subst j
      simp [off]
    simp [off, he, h]

end OAI.NumberTheory.Langlands.LatticeModifications.Step
