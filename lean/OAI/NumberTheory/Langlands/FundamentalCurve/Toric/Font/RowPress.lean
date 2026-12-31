module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.RowLink
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.Groupoid

/-!
# Encoding from arithmetic registers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link
open scoped Ac Reg

namespace Font
variable {A B C D : Type}
variable [Finite A] [Finite B] [Finite C] [Finite D]
variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

abbrev letter (A : Type) [Finite A] [Nonempty A] := Lab.ofFinite A

def gate (e : A ≃ B) : Lab.Gate (letter A) (letter B) := ⟨e,trivial⟩

variable {R : Arith} [NeutralTensor R] (r : Regs finiteKit.groupoid R)

@[implicit_reducible]
def page (A : Type) [Finite A] [Nonempty A] : Reg R :=
  ⟨(r.row (letter A)).bdl, r.neutral _, (r.row (letter A)).rank_pos_bdl⟩

def via (e : A ≃ B) : Link (page r A) (page r B) :=
  rowLink _ _ (r.iso (gate e))

def stitch (A B : Type) [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    Link (page r A ⊗ᵣ page r B) (page r (A × B)) :=
  rowLink _ _ (r.mulIso _ _)

set_option backward.isDefEq.respectTransparency.types false in
@[implicit_reducible]
def press : Press R where
  page := page r
  rank A := r.dim (letter A)
  via := via r
  stitch := stitch r
  refl A := by
    intros
    rw [via, ← rowLink_refl]
    exact congrArg _ (r.iso_id (letter A))
  trans e f := by
    unfold via
    rw [← rowLink_trans]
    exact congrArg _ (r.iso_seq (gate e) (gate f))
  tensor e f := by
    unfold via stitch
    rw [← rowLink_mul, ← rowLink_trans, ← rowLink_trans]
    exact congrArg _ (r.mulIso_nat (gate e) (gate f)).symm
  comm A B := by
    intros
    unfold via stitch
    rw [← rowLink_braid, ← rowLink_trans, ← rowLink_trans]
    apply congrArg
    exact r.braid (letter A) (letter B)
  assoc A B C := by
    intros
    unfold via stitch after before
    simp only [← rowLink_assoc, ← rowLink_refl, ← rowLink_mul, ← rowLink_trans]
    apply congrArg
    exact r.assoc (letter A) (letter B) (letter C)
end Font
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
