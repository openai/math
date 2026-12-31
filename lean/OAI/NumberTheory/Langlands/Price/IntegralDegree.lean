module

public import OAI.NumberTheory.Langlands.Price.IntegralRead
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Positive-degree tails
-/

public section

namespace OAI.NumberTheory.Langlands.Price

variable {C : TriCat.{0}} (P : Price C) {X Y : C} {p : ℝ}

lemma J_nonneg (k : ℤ) (X : C) : 0 ≤ P.J k X := P.mass_nonneg _

lemma J_le_mass (k : ℤ) (X : C) : P.J k X ≤ P.mass X := P.mass_lower_le _ X

lemma J_eq_zero_iff {k : ℤ} : P.J k X = 0 ↔ P.High (-k) X :=
  P.mass_eq_zero_iff.trans (P.cut _ X).high_iff.symm

lemma J_iso (e : CategoryTheory.Iso X Y) (k : ℤ) : P.J k X = P.J k Y :=
  P.mass_iso (P.lower_iso _ e).some

lemma J_susp (s : C.susp X Y) (k : ℤ) : P.J k Y = P.J (k + 1) X := by
  have h := P.lower_susp s (-(k + 1 : ℤ))
  rw [show -((k+1:ℤ):ℝ) + 1 = -(k:ℝ) by push_cast; ring] at h
  exact P.mass_susp h

variable {P}

lemma IsIntegral.mass_lower_eq_J (h : P.IsIntegral) (k : ℤ) (hp : -k ≤ p) (hp' : p < -k + 1)
    (X : C) : P.mass (P.lower p X) = P.J k X := by
  unfold J
  rw [← Int.cast_neg]
  exact h.mass_lower_eq (by simpa using hp) (by simpa using hp') X

lemma IsIntegral.J_one_eq_zero_iff (h : P.IsIntegral) : P.J 1 X = 0 ↔ P.Ge 0 X := by
  rw [J_eq_zero_iff]
  simpa using (h.high_iff_ge (k := -1) (X := X))

namespace Zeroth

variable {W : Ac.{0}} [Abel W] [Measured W] {H : AF C.ac W}
variable (h : P.Zeroth H)
include h

lemma J_zero (X : C) : P.J 0 X = len W (H (C.pack X)) + P.J 1 X := by
  rw [h.length, P.mass_piece (by norm_num : (-1 : ℝ) ≤ 0)]
  unfold J
  simp

lemma length_le_J (X : C) : len W (H (C.pack X)) ≤ P.J 0 X := by
  rw [h.J_zero]
  exact le_add_of_nonneg_right (P.J_nonneg 1 X)

lemma length_le_mass (X : C) : len W (H (C.pack X)) ≤ P.mass X :=
  (h.length_le_J X).trans (P.J_le_mass 0 X)

lemma of_high (hx : P.High 0 X) : aid (H (C.pack X)) = 0 := by
  apply len_faithful
  rw [h.length]
  exact P.mass_of_isZero (P.piece_zero_high _ hx)

open CategoryTheory

variable {Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma epic (t : C.tri f g) (hx : P.High (-1) X) :
    (H.map (C.packMor g)).Epic := by
  obtain ⟨_, _, t'⟩ := C.cone g
  have hs := P.high_shift (t.susp t') hx (by norm_num : (0 : ℝ) ≤ -1+1)
  exact (h.exact t').epic_iff.mpr (IsZeroA.eq_to (h.of_high hs) _)

lemma J_zero_cone (t : C.tri f g) (hx : P.High (-1) X) (hy : P.High (-1) Y) :
    P.J 0 Z = len W (H.map (C.packMor f)).range.quot := by
  have hz := P.high_right t.ext hy hx (by norm_num)
  have hz' : P.J 1 Z = 0 := by simpa only [J_eq_zero_iff, Int.cast_one] using hz
  rw [h.J_zero, hz', add_zero, ← (len W).rk_epic (h.epic t hx),
    (len W).rk_eq_quot_ker, ← (h.exact t).range]

lemma J_one_fiber (t : C.tri f g) (hy : P.High (-1) Y) (hz : P.High (-1) Z) :
    P.J 1 X = len W (H.map (C.packMor g)).range.quot := by
  obtain ⟨_, _, t'⟩ := C.cone g
  rw [← h.J_zero_cone t' hy hz, P.J_susp (t.susp t'), zero_add]

end Zeroth

end OAI.NumberTheory.Langlands.Price
