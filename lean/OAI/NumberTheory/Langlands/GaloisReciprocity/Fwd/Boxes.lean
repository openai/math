module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsProbe

/-!
# Partnering boxes

Elementary API for `SlotsProbe`. Producing families of prescribed mass.
Pairs of complementary boxes.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

variable {L d : ℝ}

/-- Box on a given band with prescribed mass. -/
@[simps band]
def boxOn (I : FBand L) (m : ℝ) (h : 0 < m) : Box L where
  band := I
  age := m / I.len
  pos := div_pos h I.len_pos

@[simp] theorem boxOn_mass (I : FBand L) (m : ℝ) (h : 0 < m) :
    (boxOn I m h).mass = m :=
  div_mul_cancel₀ _ I.len_pos.ne'

theorem exists_box_at (hL : 0 < L) {m : ℝ} (hm : 0 < m) (x : ℝ) :
    ∃ B : Box L, B.mass = m ∧ B.band.lo = x :=
  ⟨boxOn ⟨x, x + L, lt_add_of_pos_right x hL, (add_sub_cancel_left x L).le⟩ m hm,
    boxOn_mass .., rfl⟩

theorem exists_box (hL : 0 < L) {m : ℝ} (hm : 0 < m) :
    ∃ B : Box L, B.mass = m := by
  obtain ⟨B,h,_⟩ := exists_box_at hL hm 0
  exact ⟨B,h⟩

theorem exists_small (hL : 0 < L) (hd : 0 < d) :
    ∃ B : Box L, B.mass < d := by
  obtain ⟨B,h⟩ := exists_box hL (half_pos hd)
  exact ⟨B,h ▸ half_lt_self hd⟩

theorem mass_shift (B : Box L) (t : ℝ) :
    (B.shift t).mass = B.mass := by
  simp only [Box.mass, Box.shift_age, Box.shift_band, FBand.shift_len]

variable {B C : Box L}

theorem len_mono : Monotone (FBand.len (L := L)) :=
  fun _ _ h => sub_le_sub h.2 h.1

theorem mass_mono : Monotone (Box.mass (L := L)) :=
  fun B C h => mul_le_mul h.2 (len_mono h.1) B.band.len_pos.le C.pos.le

theorem Apart.symm (h : Apart B C) : Apart C B := Disjoint.symm h

theorem Apart.ne (h : Apart B C) : B ≠ C := by
  rintro rfl
  have h' : B.band.hi ∈ B.band.region := ⟨B.band.lt, le_rfl⟩
  exact Set.disjoint_left.mp h h' h'

theorem Apart.of_le (h : B.band.hi ≤ C.band.lo) : Apart B C :=
  Set.Ioc_disjoint_Ioc_of_le h

theorem Apart.family [DecidableEq (Box L)] (h : Apart B C)
    (hm : B.mass + C.mass ≤ d) : Family d {B,C} := by
  rw [Family, Finset.sum_pair h.ne, Finset.coe_insert, Finset.coe_singleton, pairwise_pair]
  exact ⟨fun _ => ⟨h, h.symm⟩, hm⟩

theorem Family.fit {s : Finset (Box L)} (h : Family d s) (hm : B ∈ s) :
    B.mass ≤ d :=
  (Finset.single_le_sum (fun C _ => C.mass_pos.le) hm).trans h.2

theorem Partners.symm (h : Partners d B C) : Partners d C B :=
  ⟨h.1.symm, (add_comm ..).trans h.2⟩

theorem Partners.left_lt (h : Partners d B C) : B.mass < d :=
  (lt_add_of_pos_right _ C.mass_pos).trans_eq h.2

theorem Partners.right_lt (h : Partners d B C) : C.mass < d := h.symm.left_lt

theorem common_partner (h : B.mass < d) (he : B.mass = C.mass) :
    ∃ A : Box L, Partners d B A ∧ Partners d C A := by
  have hL := B.band.len_pos.trans_le B.band.len_le
  obtain ⟨A,hA,hlo⟩ := exists_box_at hL (sub_pos.mpr h) (max B.band.hi C.band.hi)
  have hb : B.mass + A.mass = d := by rw [hA, add_sub_cancel]
  exact ⟨A, ⟨Apart.of_le (hlo.symm ▸ le_max_left ..), hb⟩,
    Apart.of_le (hlo.symm ▸ le_max_right ..), he ▸ hb⟩

theorem exists_partner (h : B.mass < d) :
    ∃ A : Box L, Partners d B A := by
  obtain ⟨A,hA,_⟩ := common_partner h rfl
  exact ⟨A,hA⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
