module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Shutter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay

/-! Masked bills and deficit. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

variable {K : Sky} {S : Static} {F : Surface K S} (hf : F.SlotLaw)
    {X : Shape K} {A : Alphabet}

def charge (x : (F.slot X).Cut A) : ℝ := ((F.fee X).bill x).toReal

def defect (x y : (F.slot X).Cut A) : ℝ :=
  charge x + charge y - charge (x ⊔ y)

def Paid (x : (F.slot X).Cut A) : Prop := (F.fee X).bill x < ⊤

theorem paid_top : Paid (⊤ : (F.slot X).Cut A) := by simp [Paid]

variable {x y : (F.slot X).Cut A}

theorem Paid.coe_charge (h : Paid x) : (charge x : EReal) = (F.fee X).bill x :=
  EReal.coe_toReal (ne_of_lt h)
    (ne_of_gt (lt_of_lt_of_le (by simp) ((F.fee X).bill_nonneg x)))

theorem Paid.sup (h : Paid x) (g : Paid y) : Paid (x ⊔ y) :=
  ((F.fee X).bill_sup_le ..).trans_lt (EReal.add_lt_top (ne_of_lt h) (ne_of_lt g))

theorem Paid.inf (h : Paid x) (g : Paid y) : Paid (x ⊓ y) :=
  (le_add_of_nonneg_left ((F.fee X).bill_nonneg _)).trans_lt
    (((F.fee X).bill_submod ..).trans_lt (EReal.add_lt_top (ne_of_lt h) (ne_of_lt g)))

namespace Shutter

include hf

variable (p q : Shutter K)


theorem charge_scalar (hx : X.Regular) (hp : (p.shape X).Regular) :
    charge (p.cut (⊤ : (F.slot X).Cut A)) = (p.shape X).energy + X.spread (p.shape X) := by
  rw [charge, cut_top, hf.bill_into_top (p.mask X).starts rfl hp hx, EReal.toReal_coe]

theorem paid_cut (hx : X.Regular) (hp : (p.shape X).Regular) (h : Paid x) : Paid (p.cut x) := by
  refine Paid.inf ?_ h
  rw [Paid, hf.bill_into_top (p.mask X).starts rfl hp hx]
  exact EReal.coe_lt_top _

variable (x y)

theorem rk_split (hd : Disjoint p.set q.set) :
    rk ((p ⊔ q).cut x) = rk (p.cut x) + rk (q.cut x) := by
  rw [sup_cut _ _ hf, ← rk_sup_add_rk_inf, cut_disjoint p q hf x hd, rk_bot, add_zero]

theorem rdist_split (hd : Disjoint p.set q.set) :
    rdist ((p ⊔ q).cut x) ((p ⊔ q).cut y) =
      rdist (p.cut x) (p.cut y) + rdist (q.cut x) (q.cut y) := by
  simp only [rdist, gap, ← cut_inf, rk_split hf _ p q hd]
  ring

end Shutter
end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
