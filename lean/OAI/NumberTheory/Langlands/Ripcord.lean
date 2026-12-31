module

public import OAI.NumberTheory.Langlands.PagesOverlap
public import OAI.NumberTheory.Langlands.Equip
public import OAI.NumberTheory.Langlands.Book.Book
public import OAI.NumberTheory.Langlands.ConeLine

/-!
# Adding or taking away one digit

A `Ripcord` singles out one coordinate of an encoding, hence a positive
and negative reading line. Given nested readings `r ≤ s` preserved by
pulling the cord (i.e. `r` ignores, `s` has the singled digit), we get
additive identities for their points. We require the joint readings to
record exactly what's indicated.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

structure Ripcord (Ω A : Type) where
  Rest : Type
  e : Ω ≃ A × Rest

namespace Ripcord

variable {Ω A : Type} (T : Ripcord Ω A)

def digit (x : Ω) : A := (T.e x).1
def leftovers (x : Ω) : T.Rest := (T.e x).2

lemma equip : Equip T.digit := ⟨_, T.e, fun _ => rfl⟩
lemma equipLeft : Equip T.leftovers := Equip.prod_snd.comp (.equiv _)

def pos : Reading Ω := T.equip.read
def neg : Reading Ω := T.equipLeft.read

variable [Finite Ω] [Nonempty Ω]

instance : Finite T.Rest := Finite.of_surjective T.leftovers T.equipLeft.surjective
instance : Nonempty T.Rest := Nonempty.map T.leftovers inferInstance

variable [Finite A] [Nonempty A]

omit [Finite Ω] [Finite A] [Nonempty A] in
lemma mass_pos : T.pos.part.mass = Real.log (Nat.card A) := by
  rw [Partn.mass, Partn.count_eq (p := T.pos.part) rfl T.equip.surjective]

omit [Finite A] [Nonempty A] in
lemma energy_pos : T.pos.point.energy = Real.log (Nat.card A) := by
  rw [Reading.energy_point, mass_pos]

lemma energy_neg : T.neg.negPoint.energy = Real.log (Nat.card A) := by
  rw [Reading.energy_negPoint, Partn.mass,
    Partn.count_eq (p := T.neg.part) rfl T.equipLeft.surjective,
    Nat.card_congr T.e, log_card_prod, add_sub_cancel_right]

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X)

omit [Nonempty A] in
lemma opposite : ConeOpposite (B T.pos.point) (B T.neg.negPoint) := by
  have posEq : T.pos = ((⊤ : Reading A).prod ⊥).comap T.e := by
    ext
    simp
    rfl
  have negEq : T.neg = ((⊥ : Reading A).prod ⊤).comap T.e := by
    ext
    simp
    rfl
  rw [ConeOpposite, posEq, negEq, Reading.point_comap, Reading.negPoint_comap,
    Reading.point_prod, Reading.negPoint_prod, Reading.point_top, Reading.point_bot,
    Reading.negPoint_top, Reading.negPoint_bot]
  change coneAdd ((B.relabel T.e).left _) ((B.relabel T.e).left _) = 0
  rw [← (Page.one A).point_const, ← (Page.one A).point_const, ← Book.map_point_add]
  change (B.relabel T.e).left ((Page.one A).point (1 + -1)) = 0
  rw [add_neg_cancel, Page.point_zero, Book.map_zero]

end Ripcord

namespace Book

variable {Ω : Type} [Finite Ω] [Nonempty Ω]
variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X)

lemma pairing_neg_pos_of_le {p q : Reading Ω} (h : q ≤ p) :
    pairing (B p.negPoint) (B q.point) = 0 := by
  rw [pairing_negPoint, pairing_comm, pairing_of_le _ h, sub_self]

lemma pairing_neg_neg_of_le {p q : Reading Ω} (h : q ≤ p) :
    pairing (B p.negPoint) (B q.negPoint) = B.rate * p.negPoint.energy := by
  rw [pairing_negPoint₂, B.pairing_neg_pos_of_le h, zero_add, Reading.energy_negPoint']

end Book

namespace Ripcord

variable {Ω A : Type} (T : Ripcord Ω A)

/-- The tab inserts between the small and large readings. -/
structure Fits (r s : Reading Ω) : Prop where
  miss : r ≤ T.neg
  same (x y) : s.part.same x y ↔ r.part.same x y ∧ T.digit x = T.digit y

variable {T} {r s : Reading Ω}

lemma Fits.pos_le (h : T.Fits r s) : T.pos ≤ s :=
  show T.pos.part ≤ _ from Partn.le_def.mpr fun _ _ e => ((h.same _ _).mp e).2

lemma Fits.le (h : T.Fits r s) : r ≤ s :=
  show r.part ≤ _ from Partn.le_def.mpr fun _ _ e => ((h.same _ _).mp e).1

variable [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]

lemma Fits.mass (h : T.Fits r s) :
    s.part.mass = r.part.mass + Real.log (Nat.card A) := by
  let read := fun x => (r.part.label x, T.digit x)
  have hp : Partn.ofFun read = s.part := by
    ext x y
    change (⟨_, _⟩ : _ × _) = ⟨_, _⟩ ↔ _
    rw [Prod.mk.injEq, h.same, Partn.label, Partn.label, Quotient.eq]
    rfl
  have hs : Function.Surjective read := by
    rintro ⟨i, a⟩
    obtain ⟨x, rfl⟩ := r.part.label_surjective i
    refine ⟨T.e.symm (a, T.leftovers x), Prod.ext ?_ ?_⟩
    · refine Quotient.sound (Partn.le_def.mp h.miss ?_)
      change (T.e _).2 = _
      rw [Equiv.apply_symm_apply]
    · exact congrArg Prod.fst (T.e.apply_symm_apply _)
  have : Nonempty r.part.Label := Nonempty.map r.part.label inferInstance
  rw [Partn.mass, Partn.count_eq hp hs, log_card_prod]
  rfl

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X)

private lemma sum_test (x y z : X)
    (h : pairing x x + pairing y y + 2 * pairing x y + pairing z z ≤
      2 * (pairing x z + pairing y z)) :
    coneAdd x y = z := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_coneAdd_self]
  exact sub_nonpos.mpr <| h.trans <| mul_le_mul_of_nonneg_left (pairing_coneAdd_ge ..) (by norm_num)

lemma Fits.insert (h : T.Fits r s) :
    coneAdd (B T.pos.point) (B r.point) = B s.point := by
  have hk := (T.opposite B).sum_le (B r.point)
  rw [pairing_comm _ (B T.neg.negPoint), B.pairing_neg_pos_of_le h.miss,
    add_zero, pairing_comm] at hk
  apply sum_test
  rw [B.pairing_of_le h.pos_le, B.pairing_of_le h.le]
  simp only [pairing_self, Book.dist_zero_sq, Reading.energy_point, h.mass, T.mass_pos]
  linarith

lemma Fits.pull (h : T.Fits r s) :
    coneAdd (B T.neg.negPoint) (B s.point) = B r.point := by
  have hk := (T.opposite B).sum_le (B s.point)
  rw [pairing_comm, B.pairing_of_le h.pos_le, T.mass_pos, pairing_comm] at hk
  apply sum_test
  rw [B.pairing_neg_pos_of_le h.miss, pairing_comm (B s.point) (B r.point),
    B.pairing_of_le h.le]
  simp only [pairing_self, Book.dist_zero_sq, energy_neg, Reading.energy_point, h.mass]
  linarith

end Ripcord

/-! ## Ripcords from shifts -/

namespace Ripcord

variable {Ω A : Type} [AddCommGroup Ω] [AddCommGroup A]

/-- No additivity needed beyond equivariance for certain shifts. -/
def fromShift (r : Ω → A) (t : A → Ω) (h : ∀ a x, r (x + t a) = r x + a) :
    Ripcord Ω A where
  Rest := {x | r x = 0}
  e := {
    toFun x := (r x, ⟨x - t (r x), by
      have hr := h (r x) (x - t (r x))
      rw [sub_add_cancel] at hr
      exact add_right_cancel (hr.symm.trans (zero_add _).symm)⟩)
    invFun z := z.2.val + t z.1
    left_inv x := sub_add_cancel ..
    right_inv z := by
      obtain ⟨a, x, hx⟩ := z
      apply Prod.ext
      · change r (x + t a) = a
        rw [h, hx, zero_add]
      · apply Subtype.ext
        change x + t a - t (r (x + t a)) = x
        rw [h, hx, zero_add, add_sub_cancel_right]
  }

lemma digit_fromShift (r : Ω → A) (t : A → Ω) (h) : (fromShift r t h).digit = r := rfl

lemma neg_same_fromShift (r : Ω → A) (t : A → Ω) (h) (x y) :
    (fromShift r t h).neg.part.same x y ↔ x - y = t (r x) - t (r y) := by
  exact (Subtype.ext_iff (a1 := (fromShift r t h).leftovers x)
    (a2 := (fromShift r t h).leftovers y)).trans sub_eq_sub_iff_sub_eq_sub

end Ripcord

theorem Equip.of_shift {Ω A : Type} [AddCommGroup Ω] [AddCommGroup A]
    (r : Ω → A) (h : ∀ a, ∃ t, ∀ x, r (x + t) = r x + a) : Equip r := by
  choose t ht using h
  exact (Ripcord.fromShift r t ht).equip

end OAI.NumberTheory.Langlands
