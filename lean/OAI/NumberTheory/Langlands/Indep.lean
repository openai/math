module

public import OAI.NumberTheory.Langlands.Equip.EquipPlus
public import OAI.NumberTheory.Langlands.Book.Book
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Independent readings

Two readings, jointly uniform. Exact score laws in a book.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Reading
variable {Ω : Type} {r s : Reading Ω}

/-- Two readings are independent if the pair of outcomes is uniform on the product set. -/
def Indep (r s : Reading Ω) : Prop := Equip fun x => (r.part.label x, s.part.label x)

namespace Indep

theorem symm (h : r.Indep s) : s.Indep r := Equip.swap h

def joint (h : r.Indep s) : Reading Ω := Equip.read h

set_option backward.isDefEq.respectTransparency.types false in
theorem joint_part (h : r.Indep s) : h.joint.part = r.part ⊔ s.part := by
  ext
  simp [joint, Equip.read_same]

theorem le_joint_left (h : r.Indep s) : r ≤ h.joint :=
  Reading.le_def.mpr (h.joint_part.symm ▸ le_sup_left)

theorem le_joint_right (h : r.Indep s) : s ≤ h.joint :=
  Reading.le_def.mpr (h.joint_part.symm ▸ le_sup_right)

variable [Finite Ω] [Nonempty Ω]

theorem of_equip {α β : Type} {f : Ω → α} {g : Ω → β}
    (h : Equip (fun x => (f x, g x)))
    (hr : r.part ≤ Partn.ofFun f) (hs : s.part ≤ Partn.ofFun g) : r.Indep s :=
  h.weaken r.equip s.equip
    (fun _ _ hxx => Quotient.sound (Partn.le_def.mp hr hxx))
    (fun _ _ hxx => Quotient.sound (Partn.le_def.mp hs hxx))

theorem mono (h : r.Indep s) {r' s' : Reading Ω} (hr : r' ≤ r) (hs : s' ≤ s) : r'.Indep s' :=
  of_equip h (by rw [Partn.ofFun_label]; exact hr) (by rw [Partn.ofFun_label]; exact hs)

theorem joint_mass (h : r.Indep s) :
    h.joint.part.mass = r.part.mass + s.part.mass := by
  simp only [Partn.mass, Partn.count_eq (p := h.joint.part) rfl (Equip.surjective h),
    Nat.card_prod]
  simpa [Partn.count] using Real.log_mul (by exact_mod_cast r.part.count_pos.ne')
    (by exact_mod_cast s.part.count_pos.ne')

omit [Finite Ω] [Nonempty Ω] in
theorem exists_page (h : r.Indep s) :
    ∃ (ι : Type) (_ : Fintype ι) (p : Page Ω ι) (a b : Set ι),
      Disjoint a b ∧ p.read a = r ∧ p.read b = s := by
  obtain ⟨T, e, he⟩ := h
  let p := (((Page.one _).prod (Page.one _)).prod (Page.one _)).comap e
  refine ⟨_, inferInstance, p, {Sum.inl (.inl ())}, {Sum.inl (.inr ())}, by simp, ?_, ?_⟩
  · ext x y
    simp [p, ← he]
    exact Partn.label_eq
  · ext x y
    simp [p, ← he]
    exact Partn.label_eq

end Indep
end Reading

namespace Book

variable {X : Type*} [MetricSpace X] [Zero X]
variable {Ω : Type} [Finite Ω] [Nonempty Ω] (B : Book Ω X)
variable {r s t : Reading Ω}

theorem pairing_indep (h : r.Indep s) : pairing (B r.point) (B s.point) = 0 := by
  obtain ⟨ι, _, p, a, b, hd, rfl, rfl⟩ := h.exists_page
  simp [B.pairing_read, Set.disjoint_iff_inter_eq_empty.mp hd, Partn.mass]

variable [CAT0Cone X]

omit [Nonempty Ω] in
theorem add_joint (h : r.Indep s) :
    coneAdd (B r.point) (B s.point) = B h.joint.point := by
  obtain ⟨ι, _, p, a, b, hd, rfl, rfl⟩ := h.exists_page
  have eq : h.joint = p.read (a ∪ b) :=
    Reading.ext (by rw [h.joint_part]; exact (p.part_union ..).symm)
  rw [eq, ← Page.point_indicator, ← Page.point_indicator, ← Page.point_indicator,
    ← B.map_point_add, Set.indicator_union_of_disjoint hd]
  rfl

omit [Nonempty Ω] in
theorem negAdd_joint (h : r.Indep s) :
    coneAdd (B r.negPoint) (B s.point) = B h.joint.negPoint := by
  obtain ⟨ι, _, p, a, b, hd, rfl, rfl⟩ := h.exists_page
  have eq : h.joint = p.read (a ∪ b) :=
    Reading.ext (by rw [h.joint_part]; exact (p.part_union ..).symm)
  rw [eq, ← Page.point_indicator_sub_one, ← Page.point_indicator,
    ← Page.point_indicator_sub_one, ← B.map_point_add, Set.indicator_union_of_disjoint hd,
    sub_add_eq_add_sub]
  rfl

theorem pairing_of_add_le {x : BookPoint Ω}
    (he : coneAdd (B x) (B s.point) = B r.point) (hle : r ≤ s) :
    pairing (B x) (B s.point) = -(B.rate * x.energy) := by
  have h₁ := pairing_coneAdd_self (B x) (B s.point)
  have h₂ := pairing_coneAdd_right (B x) (B s.point)
  rw [he, pairing_self (B x), dist_zero_sq, B.pairing_of_le le_rfl] at h₁
  rw [he, B.pairing_of_le hle] at h₂
  linarith only [h₁, h₂]

omit [Nonempty Ω] in
theorem neg_add_full (r : Reading Ω) :
    coneAdd (B r.negPoint) (B (BookPoint.const 1)) = B r.point := by
  rw [← map_shift]
  congr 1
  ext t
  rw [Reading.negPoint, BookPoint.cut_shift, BookPoint.cut_shift]
  simp

theorem pairing_neg_full (r : Reading Ω) :
    pairing (B r.negPoint) (B (BookPoint.const 1)) = -(B.rate * r.negPoint.energy) := by
  rw [← Reading.point_top]
  apply B.pairing_of_add_le _ (le_top : r ≤ ⊤)
  rw [Reading.point_top, B.neg_add_full]

theorem pairing_neg_of_le (h : s ≤ r) :
    pairing (B r.negPoint) (B s.point) = 0 := by
  have aux : pairing (B (BookPoint.const (-1))) (B s.point) = -(B.rate * s.part.mass) := by
    rw [← B.pairing_of_le (le_top : s ≤ ⊤), pairing_comm (B s.point), Reading.point_top]
    obtain ⟨ι, _, p, x, hx⟩ := s.point.exists_page
    rw [hx, ← p.point_const, ← p.point_const, B.pairing_point, B.pairing_point, ← mul_neg,
      ← Page.dot_neg_left]
    rfl
  rw [Reading.negPoint, B.pairing_shift, aux, pairing_comm, B.pairing_of_le h, add_neg_cancel]

/-- If r and s are complementary then hiding s (negative score)
plus reading s jointly with t is the same as reading t. -/
theorem negAdd_cancel (h : r.Indep s) (htop : h.joint = ⊤) (ht : t ≤ r) :
    coneAdd (B r.negPoint) (B (h.symm.mono le_rfl ht).joint.point) = B t.point := by
  have hs : coneAdd (B r.negPoint) (B s.point) = 0 := by
    rw [B.negAdd_joint h, htop, Reading.negPoint_top, B.map_zero]
  have hp := h.symm.mono le_rfl ht
  have hf : FlatTriangle (B r.negPoint) (B s.point) (B t.point) :=
    .of_pairing_coneAdd (by rw [hs, B.pairing_neg_of_le ht, B.pairing_indep hp]; simp)
  rw [← B.add_joint hp, ← hf.assoc, hs]
  simp

end Book
end OAI.NumberTheory.Langlands
