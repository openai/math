module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Bars

/-! Totalized window maps to handle exceptional indices. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

namespace Tower

variable {H : Stage} {M : H.Motion}
variable {T S R : Tower M} {L K : T.Lat} {A B : S.Lat} {P Q : R.Lat}

namespace Hom

variable {f g : T ⟶ₜ S}

open Classical in
/-- Window map, zero when not compatible. -/
def peek (f : T ⟶ₜ S) (L K : T.Lat) (A B : S.Lat) : L.window K ⟶ₒ A.window B :=
  if h : f.Sends L A ∧ f.Sends K B then f.win h.1 h.2 else 0

theorem peek_eq (h : f.Sends L A) (k : f.Sends K B) :
    f.peek L K A B = f.win h k := dite_eq_left ⟨h, k⟩

theorem peek_cls (h : f.Sends L A) (k : f.Sends K B) (x) :
    f.peek L K A B (L.cls K x) = A.cls B ⟨_, h x.property⟩ := by
  rw [peek_eq h k, win_cls]

theorem comp_peek {g : S ⟶ₜ R} (h : f.Sends L A) (k : f.Sends K B)
    (p : g.Sends A P) (q : g.Sends B Q) :
    (g.comp f).peek L K P Q = (g.peek A B P Q).comp (f.peek L K A B) := by
  ext z
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rw [Obj.Hom.comp_apply, peek_cls h k, peek_cls p q]
  exact peek_cls (f := g.comp f) (L := L) (K := K) (A := P) (B := Q) (fun _ hx => p (h hx)) (fun _ hx => q (k hx)) _

theorem add_peek (h : f.Sends L A) (k : f.Sends K B)
    (p : g.Sends L A) (q : g.Sends K B) :
    (f + g).peek L K A B = f.peek L K A B + g.peek L K A B := by
  have u : (f+g).Sends L A := fun _ hx => A.add_mem (h hx) (p hx)
  have v : (f+g).Sends K B := fun _ hx => B.add_mem (k hx) (q hx)
  ext z
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rw [peek_cls u v, Obj.Hom.add_apply, peek_cls h k, peek_cls p q, ← map_add]
  rfl

end Hom

namespace Lat

variable {A B C D : T.Lat}

open Classical in
/-- Window shift, zero when not compatible. -/
def peekShift (t : ℝ) (L K A B : T.Lat) : L.window K → A.window B :=
  if h : L.down t ≤ A ∧ K.down t ≤ B then shiftWin t h.1 h.2 else 0

theorem semi_peekShift (t : ℝ) (L K A B : T.Lat) :
    M.Semi t _ _ (peekShift t L K A B) := by
  unfold peekShift
  split
  · exact semi_shiftWin ..
  · exact Motion.as_src.mpr (show IsHom _ _ _ from
      (0 : (M.twist _ _) ⟶ₒ _).isHom)

theorem peekShift_eq (t : ℝ) (h : L.down t ≤ A) (k : K.down t ≤ B) :
    peekShift t L K A B = shiftWin t h k := dite_eq_left ⟨h, k⟩

abbrev peek (L K A B : T.Lat) : L.window K ⟶ₒ A.window B :=
  T.id.peek L K A B

theorem peek_eq (h : L ≤ A) (k : K ≤ B) :
    peek L K A B = trim h k := Hom.peek_eq (f := T.id) h k

theorem peekShift_zero (h : L ≤ A) (k : K ≤ B) (x) :
    peekShift 0 L K A B x = peek L K A B x := by
  rw [peekShift_eq 0 (by simpa using h) (by simpa using k), shiftWin_zero, peek_eq h k]

@[simp] theorem peek_id (L K : T.Lat) : peek L K L K = (L.window K).id := by
  ext z
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rw [peek_eq le_rfl le_rfl, trim_cls, Obj.id_apply]

theorem peek_comp (h : L ≤ A) (k : K ≤ B) (p : A ≤ C) (q : B ≤ D) :
    (peek A B C D).comp (peek L K A B) = peek L K C D :=
  (Hom.comp_peek (f := T.id) (g := T.id) h k p q).symm

end Lat

namespace Hom
variable {f : T ⟶ₜ S}

/-- Commuting square with shifts of windows. -/
theorem peek_square {C D : T.Lat} {P Q : S.Lat}
    (h : f.Sends L A) (k : f.Sends K B)
    (p : f.Sends C P) (q : f.Sends D Q)
    (t : ℝ) (u : L.down t ≤ C) (v : K.down t ≤ D)
    (a : A.down t ≤ P) (b : B.down t ≤ Q) (x) :
    Lat.peekShift t A B P Q (f.peek L K A B x) =
      f.peek C D P Q (Lat.peekShift t L K C D x) := by
  obtain ⟨y, rfl⟩ := L.cls_surj K x
  rw [Lat.peekShift_eq t u v, Lat.peekShift_eq t a b,
    peek_cls h k, Lat.shiftWin_cls, Lat.shiftWin_cls, peek_cls p q]
  exact congrArg (P.cls Q) (Subtype.ext (f.map_roll _ _).symm)

theorem peek_square' {C D : T.Lat} {P Q : S.Lat}
    (h : f.Sends L A) (k : f.Sends K B)
    (p : f.Sends C P) (q : f.Sends D Q)
    (u : L ≤ C) (v : K ≤ D) (a : A ≤ P) (b : B ≤ Q) :
    (Lat.peek A B P Q).comp (f.peek L K A B) =
      (f.peek C D P Q).comp (Lat.peek L K C D) := by
  ext z
  rw [Obj.Hom.comp_apply, Obj.Hom.comp_apply, ← Lat.peekShift_zero a b, ← Lat.peekShift_zero u v]
  exact peek_square h k p q _ (by simpa) (by simpa) (by simpa) (by simpa) _

end Hom

namespace Lat

variable {A B C D : T.Lat}

theorem shift_square {P Q : T.Lat} (h : L ≤ A) (k : K ≤ B)
    (p : C ≤ P) (q : D ≤ Q)
    (t : ℝ) (u : L.down t ≤ C) (v : K.down t ≤ D)
    (a : A.down t ≤ P) (b : B.down t ≤ Q) (x) :
    peekShift t A B P Q (peek L K A B x) = peek C D P Q (peekShift t L K C D x) :=
  Hom.peek_square (f := T.id) h k p q t u v a b x

end Lat
end Tower
end OAI.NumberTheory.ShaFiniteness
