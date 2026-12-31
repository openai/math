module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid.GridBin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Selector
public import OAI.NumberTheory.Langlands.EN.Print
public import OAI.NumberTheory.Langlands.SGBinPost
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

/-! # Grid consistency in metric systems -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped SG

def SGBin.iso {G : SG} {C : Ac} [Tensor C] [Rows C]
    {F E D : SGFun G (Row.core C)} (p : SGBin F E D) (X) :
    (F.row X * E.row X).Iso (D.row X) :=
  p.app X

namespace ArithmeticIntersections.Selection.Grid

open EN Filter

variable {K L : LabelKit} (R : Grid K L)
    {C : Ac} [Tensor C] [Rows C]

def join (F : SGFun L.groupoid (Row.core C)) (d : Slice) (A) :
    (F.row (R.part d.lhs A) * F.row (R.part d.rhs A)).Iso
      (F.row (R.part d.total A)) :=
  (F.mulIso _ _).trans (F.iso (R.combine d A))

theorem join_eq (F : SGFun L.groupoid (Row.core C)) (d : Slice) (A) :
    R.join F d A = ((R.bin d).post F).iso A := rfl

variable {S : LMS C}
    {F : SGFun L.groupoid (Row.core C)} {A : Lab K}

variable (F) in
def Combines (x : ∀ t, S (F.row (R.part t A))) (d : Slice) : Prop :=
  S.act (R.join F d A) (S.mul (x d.lhs) (x d.rhs)) = x d.total

variable (F) in
def Coherent (x : ∀ t, S (F.row (R.part t A))) : Prop :=
  ∀ᶠ d in Slice.tests, R.Combines F x d

theorem combines_zero (F : SGFun L.groupoid (Row.core C)) (A d) :
    R.Combines (S := S) F (A := A) (fun _ => 0) d := by simp [Combines]

theorem Combines.solar {R : Grid K L} {T : LMS C}
    {x : ∀ t, S (F.row (R.part t A))} {d} (hx : R.Combines F x d)
    (s : LMS.Solar S T) : R.Combines F (fun t => s (x t)) d := by
  rw [Combines, ← s.map_mul, ← s.map_act, hx]

theorem coherent_print {G : Geo L} {a} (P : Print G S F a)
    (x : ∀ t, State G (R.part t A)) :
    R.Coherent F (fun t => P (x t)) ↔ R.Consistent x := by
  unfold Coherent Consistent
  apply eventually_congr
  exact .of_forall fun d => by
    rw [Combines, join, S.act_trans, ← P.map_tens, ← P.map_push, P.inj]

end ArithmeticIntersections.Selection.Grid
end OAI.NumberTheory.Langlands
