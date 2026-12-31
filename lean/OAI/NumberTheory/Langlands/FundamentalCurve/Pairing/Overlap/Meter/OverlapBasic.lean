module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Meter.Overlap

/-! # Overlap inequalities -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap

open Filter Topology

variable {L M : Type*} [Lattice L] [Lattice M]

namespace Meter

variable (m : Meter L)

theorem gain_nonneg (x y) : 0 ≤ m.gain x y := sub_nonneg.mpr (m.mono le_sup_left)

theorem gain_induction (x y) : m.gain x y = m.d y - m.d (x ⊓ y) := by
  unfold gain; linarith [m.add x y]

theorem touch_nonneg (A B C) : 0 ≤ m.touch A B C :=
  sub_nonneg.mpr (m.mono (le_inf le_sup_left le_sup_left))

theorem gap_eq (A B C) : m.gap A B C = m.touch A B C + m.gain (B ⊔ C) A := by
  have h := m.add (A ⊔ B) (A ⊔ C)
  rw [show A ⊔ B ⊔ (A ⊔ C) = B ⊔ C ⊔ A by ac_rfl] at h
  unfold gap touch gain
  rw [sup_comm B A]
  linarith

theorem touch_le (A B C) : m.touch A B C ≤ m.gap A B C := by
  rw [m.gap_eq]
  exact le_add_of_nonneg_right (m.gain_nonneg ..)

theorem gap_nonneg (A B C) : 0 ≤ m.gap A B C :=
  (m.touch_nonneg ..).trans (m.touch_le ..)

theorem triangle (x y z) : m.gain x z ≤ m.gain x y + m.gain y z := by
  rw [add_comm]; exact sub_nonneg.mp (m.gap_nonneg y x z)

/-- Dual gain reverses endpoints. -/
theorem flip_gain (x y : L) : m.flip.gain x y = m.gain y x := by
  rw [m.gain_induction, inf_comm y]
  change -m.d (x ⊓ y) - -m.d x = _
  abel

theorem flip_gap (A B C : L) : m.flip.gap A B C = m.gap A B C := by
  erw [gap, m.flip_gain, m.flip_gain, m.flip_gain]
  unfold gap gain
  rw [sup_comm C A, sup_comm A B, sup_comm C B]
  abel

theorem flip_touch (A B C : L) :
    m.flip.touch A B C = m.d A - m.d ((A ⊓ B) ⊔ (A ⊓ C)) := by
  change -m.d ((A ⊓ B) ⊔ (A ⊓ C)) - -m.d A = _
  abel

theorem gap_le (A B C : L) :
    m.gap A B C ≤ m.touch A B C + m.flip.touch A B C := by
  rw [gap_eq, m.flip_touch, m.gain_induction, inf_comm _ A]
  have h : (A ⊓ B) ⊔ (A ⊓ C) ≤ A ⊓ (B ⊔ C) :=
    sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  linarith [m.mono h]

/-- Corner increment minus touch = change of translation gain on joining A with C. -/
theorem corner_sub (A B C D) :
    m.corner A B C D - m.touch A B C =
      m.gain (A ⊔ C) (B ⊔ D) - m.gain A B := by
  have h := m.add (A ⊔ B) (A ⊔ C)
  rw [show A ⊔ B ⊔ (A ⊔ C) = A ⊔ B ⊔ C by ac_rfl] at h
  unfold corner touch gain
  rw [show A ⊔ C ⊔ (B ⊔ D) = A ⊔ B ⊔ C ⊔ D by ac_rfl]
  linarith

theorem submod (x y x' y') :
    m.gain (x ⊔ y) (x' ⊔ y') + m.gain (x ⊓ y) (x' ⊓ y') ≤
      m.gain x x' + m.gain y y' := by
  have h : x ⊓ y ⊔ (x' ⊓ y') ≤ (x ⊔ x') ⊓ (y ⊔ y') :=
    sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
  unfold gain
  rw [show x ⊔ y ⊔ (x' ⊔ y') = x ⊔ x' ⊔ (y ⊔ y') by ac_rfl]
  linarith [m.add x y, m.add (x ⊔ x') (y ⊔ y'), m.mono h]

end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
