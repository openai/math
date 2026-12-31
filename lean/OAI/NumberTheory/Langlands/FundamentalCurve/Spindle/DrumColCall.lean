module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumPlus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficePair
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# Column scaling of vertical calls
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}

attribute [local instance_reducible] Sheet.col

omit [Tensor C] in
lemma call_columns [Measured C] (p : Office (Sb X)) (q : ∀ c : Col, Office (Sb (c.eval X)))
    (h : ∀ c, (q c).Sound) (zero : (q .zero).d ⊥ = 0) (one : q .one = p)
    (plus : ∀ c k, (q c).Pair (q k) (q (c.plus k))) (t) (c : Col) :
    (q c).call [] t = Fintype.card c.pos * p.call [] t := by
  induction c with
  | zero =>
    rw [n_zero,Nat.cast_zero,zero_mul]
    have cost (A) : (q .zero).obj [] t A = 0 := by
      rw [Col.sbZero A ⊥, Office.obj,zero,CutTilt.bonus_nil,Sb.rk_bot]
      ring
    exact le_antisymm ((h _).toLive.call_le fun A _ => (cost A).le)
      ((cost ⊥).ge.trans ((h .zero).toLive.le_call _ _ (h _).bot))
  | one => rw [one,n_one,Nat.cast_one,one_mul]
  | plus a b ia ib => rw [(plus a b).call (h _) (h _) (h _),ia,ib,n_plus,Nat.cast_add,add_mul]

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

namespace Drum.Good

variable {d : Drum S ι X Y} (h : d.Good)
include h

lemma sound {P} (hp : M.PSD P) : (d.price P).Sound where
  toLive := h.live hp
  top := h.top
  inf := h.inf
  sup := reg_sup
  sup_mod k l := h.super_add k l hp

lemma pair (P : M.Sq d.s.slot) (c k : Col) :
    ((d.col c).price P).Pair ((d.col k).price P) ((d.col (c.plus k)).price P) where
  reg := d.reg_prod _ _
  d a b := by
    change M.eval ((d.col (c.plus k)).cash _) _ = _
    rw [h.cash_prod a b,M.add_eval]; rfl

lemma col_call (c : Col) {P : M.Sq d.s.slot} (hp : M.PSD P) (t) :
    ((d.col c).price P).call [] t = Fintype.card c.pos * (d.price P).call [] t := by
  refine call_columns _ (fun k => (d.col k).price P)
    (fun k => (h.col k).sound hp) ?_ ?_ (h.pair P) _ _
  · simp [price,cash_bot,M.zero_eval]
  · apply congrArg₂ Office.mk
    · funext K; exact propext (d.reg_one K)
    · funext K; rw [cash_one]

end Drum.Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
