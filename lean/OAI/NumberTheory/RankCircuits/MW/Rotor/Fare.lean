/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Shift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

open Tariff Stage Book

variable {R} {z w : Ink}

@[internal] def stamp (C : Cabinet) (z : Ink) : Tariff C.k := arch (tint C.E z / 2)
def label (S : Stage C.z) (z : Ink) := S.label (stamp C z)

@[legal] theorem legal_label : Legal (label S) := by unfold label; legal
@[simp] theorem stamp_zero : stamp C 0 = 0 := by simp [stamp]
@[simp] theorem label_zero : label S 0 = baseLabel S := by simp [label]

theorem Mark.fund (h : R.Mark z) : S.Fund (stamp C z) :=
  ⟨arch_nn (by trop), Modest.arch (by rw [div_right_comm]; trop -triggers only [h.mod])⟩

theorem Mark.stamp (h : R.Mark z) :
    S.fee (stamp C z) = R.p * R.charge z := by
  rw [h.fund.modest.fee_eq,h.eq,p,← Scale.res_mul (by trop) (by trop only [h.small,R.below])]
  unfold Rotor.stamp q
  rw [amount_arch]
  congr 1; field_simp [R.price.1.ne']

/-- Change a drop price through working precision. -/
theorem requote {a b : S.D.book.Label S.V} {p q}
    (h : a.Drop b p) (e : p =ₐ[S.D.r] q) (n : 0 ≤ q) :
    a.Drop b q where
  arrow := h.arrow
  solid := h.solid
  nn := n
  mod_p := by
    change p =ₐ[S.D.book.r] q at e
    trop -triggers only [e,h.mod_p]

  twist {U} u := by
    change p =ₐ[S.D.book.r] q at e
    have g := S.D.book.len_mono (le_top (a:=U))
    xtrop -triggers only [e,g,h.solid.len,S.D.book.len_nn U,h.twist u,(p-q)*S.D.book.len U]

theorem Repaint.drop (h : R.Repaint z w) :
    (label S w).Drop (baseLabel S) (R.p * R.charge z) := by
  have d := h.fresh.fund
  have t := d.modest.drop d.modest d.nn
  rw [sub_self,h.fresh.stamp] at t
  refine requote t ?_ (mul_nonneg R.pos.le h.old.le.1)
  xtrop -triggers only [h.charge,R.high,R.p*(R.charge w-R.charge z)]
