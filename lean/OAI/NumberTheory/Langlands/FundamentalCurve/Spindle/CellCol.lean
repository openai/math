module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Peel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CopyRel
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Cells in columns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

attribute [local instance_reducible] Sheet.col

open bip

variable {X Y : C} {s : Sheet S X} {c d : Col}
variable {R : RelA (c.eval X) (c.eval Y)} {T : RelA (d.eval X) (d.eval Y)}

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

lemma Cell.prod (r : Cell (s.col c) R) (t : Cell (s.col d) T) :
    Cell (s.col (c.plus d)) (R.prod T) where
  lo := by rw [RelA.ker_prod,plusReg]; exact ⟨r.lo,t.lo⟩
  hi := by rw [RelA.dom_prod,plusReg]; exact ⟨r.hi,t.hi⟩
  single := by rw [RelA.mulVal_prod,r.single,t.single,Sb.prod_bot_bot]

lemma Cell.sumProd (r : Cell (s.col c) R) (t : Cell (s.col d) T) (b : Board s) :
    sumCell (s.col (c.plus d)) (R.prod T) = sumCell (s.col c) R + sumCell (s.col d) T := by
  rw [sumCell,RelA.dom_prod, RelA.ker_prod,b.plusG r.hi t.hi,b.plusG r.lo t.lo,
    add_sub_add_comm]
  rfl

variable {A : RelA X Y}

lemma Cell.col (h : Cell s A) (c : Col) : Cell (s.col c) (copyRel c A) := by
  induction c with
  | zero =>
    have all (K : Sb (Col.zero.eval X)) : (s.col .zero).reg K := by
      rw [Col.sbZero K ⊥]; exact bBot _
    exact ⟨all _,all _,RelA.mulVal_refl⟩
  | one =>
    exact ⟨(oneReg _).mpr h.lo,(oneReg _).mpr h.hi,h.single⟩
  | plus c d ih jh => exact ih.prod jh

lemma n_zero : Fintype.card Col.zero.pos = 0 := Fintype.card_empty
lemma n_one : Fintype.card Col.one.pos = 1 := Fintype.card_unit
lemma n_plus (c d : Col) :
    Fintype.card (c.plus d).pos = Fintype.card c.pos + Fintype.card d.pos := Fintype.card_sum

lemma Cell.sumCol (h : Cell s A) (b : Board s) (c : Col) :
    sumCell (s.col c) (copyRel c A) = Fintype.card c.pos • sumCell s A := by
  induction c with
  | zero =>
    rw [sumCell,n_zero,zero_smul]
    exact sub_eq_zero.mpr (congrArg _ (Col.sbZero ..))
  | one =>
    rw [sumCell,oneG,oneG,n_one,one_smul]
    rfl
  | plus c d ih jh =>
    rw [copyRel,(h.col c).sumProd (h.col d) b,ih,jh,n_plus,add_smul]

lemma ContainsCell.col {B : RelA X Y} (h : ContainsCell s A B) (b : Board s) (c : Col) :
    ContainsCell (s.col c) (copyRel c A) (copyRel c B) where
  large := h.large.col c
  small := h.small.col c
  le := copyRel.mono h.le c
  range := by
    induction c with
    | zero => rfl
    | one => exact h.range
    | plus c d ih jh => simp only [copyRel,RelA.range_prod,ih,jh]
  sum := by rw [h.small.sumCol b, h.large.sumCol b, h.sum]

omit [Tensor C] [TensorMeasured C] in
lemma rk_bip {Z : C} (U : Sb X) (V : Sb Z) : rk (U.prod V) = rk U + rk V :=
  (len C).sb_prod ..

omit [Tensor C] [TensorMeasured C] in
lemma copySize (c : Col) (A : RelA X Y) :
    rk (copyRel c A).range = Fintype.card c.pos * rk A.range := by
  induction c with
  | zero =>
    rw [n_zero,Nat.cast_zero,zero_mul,Col.sbZero (copyRel .zero A).range ⊥]
    exact Sb.rk_bot _
  | one => rw [n_one,Nat.cast_one,one_mul]; rfl
  | plus c d ih jh =>
    rw [copyRel,RelA.range_prod,rk_bip,ih,jh,n_plus,Nat.cast_add,add_mul]

variable {Z W : C}

omit [Tensor C] [Measured C] [TensorMeasured C] in
lemma OnRel.col {a : IsoA X Z} {b : IsoA Y W} {B : RelA Z W}
    (h : OnRel a b A B) (c : Col) :
    OnRel (c.iso a) (c.iso b) (copyRel c A) (copyRel c B) := by
  intro x y
  rw [copyRel.holds, copyRel.holds]
  refine forall_congr' fun i => ?_
  simp only [Col.iso, Pack.iso, ← Mor.seq_apply, Pack.map_proj]
  rw [Mor.seq_apply,Mor.seq_apply]
  exact h ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
