module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeFuel
public import OAI.NumberTheory.Langlands.Degree.DegreeRaw

/-!
# Degree retail in office
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


namespace Office
variable {L : Type*} [CompleteLattice L] [Ranked L]

def retail (D : Degree L) : Office L :=
  ⟨D.rawP,D.rawD⟩

def cell (p : Office L) {a b : L} (h : a ≤ b) : Office (RankIcc h) :=
  ⟨fun x => p.reg x.val, fun x => p.d x.val - p.d a⟩

structure Sells (p : Office L) (D : Degree L) : Prop where
  reg (x) : p.reg x ↔ D x ≠ ⊥
  sell {x} : p.reg x → D x = p.d x

lemma sells (D : Degree L) : (retail D).Sells D :=
  ⟨fun _ => Iff.rfl,fun hx => (D.coe_rawD hx).symm⟩

namespace Sells
variable {p : Office L} {D : Degree L} (h : p.Sells D)
include h

lemma value {x} (hx : p.reg x) : p.d x = (D x).toReal := by
  rw [h.sell hx,EReal.toReal_coe]

lemma top : p.reg ⊤ := (h.reg _).mpr D.top_ne_bot

lemma total : D.total = p.d ⊤ := (h.value h.top).symm

lemma link : p.Link (retail D) id :=
  ⟨Function.surjective_id,Iff.rfl,fun _ => rfl,fun x => (h.reg x).symm,
   fun _ hx => (h.value hx).symm⟩

variable [CutOK L]

lemma cell {a b : L} (hab : a ≤ b) (ha hb) :
    (p.cell hab).Sells (D.slice hab ha hb) where
  reg x := (h.reg x.val).trans (D.slice_ne_bot_iff ..).symm
  sell {x} hx := by
    rw [D.slice_apply,h.sell (x := x.val) hx,h.sell ((h.reg a).mpr ha), ← EReal.coe_sub]
    rfl



lemma shift (a) : (p.shift a).Sells (D + Degree.flat (-a)) where
  reg x := by simp [Office.shift,h.reg,Degree.flat_apply,-EReal.coe_mul]
  sell {x} hx := by
    rw [Degree.add_apply,Degree.flat_apply,h.sell hx,← EReal.coe_add, neg_mul, ← sub_eq_add_neg]
    rfl

lemma basic (t) : p.call [] t = D.profit t := by
  rw [← h.link.simpleCall,call_nil]
  exact D.rawProfit_eq t

lemma call (J : CutTilt L) (t) :
    p.call J t = (D + J.degree).profit t := by
  let q : Office L := ⟨p.reg, fun x => p.d x + J.bonus x⟩
  have k : q.Sells (D + J.degree) :=
    ⟨fun x => by simp [q,h.reg],fun hx => by
      rw [Degree.add_apply,h.sell hx,CutTilt.degree_apply,← EReal.coe_add]⟩
  rw [← k.basic,call_nil]
  rfl
end Sells

end Office

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
