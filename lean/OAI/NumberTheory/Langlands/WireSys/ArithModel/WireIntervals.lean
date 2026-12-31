module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
public import OAI.NumberTheory.Langlands.TensorSq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm

/-!
# Sum and tensor on wire intervals

Summing presentations gives the presentation to use for graph tests.
Tensor interval formula, both generic and code intervals.
-/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

@[expose] public noncomputable section

open scoped Ac
open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} (M : S.ArithModel)
  {V W : C} {X Y : M.R.G}
  (p : Sq (M.bundle V).gen X) (q : Sq (M.bundle W).gen Y)

/-- Presentation of the sum. -/
def bipSq : Sq (M.bundle (bip V W)).gen (bip X Y) :=
  let i := M.R.gen.iso (M.F.bipIso V W)
  (Sq.epi i.hom i.hom_epic).seq (p.prod q)

theorem bipSq_lo :
    (M.bipSq p q).lo =
      (M.R.gen.iso (M.F.bipIso V W)).hom.pull (p.lo.prod q.lo) := by
  simp only [bipSq, Sq.seq_lo, Sq.epi_pull, Sq.prod_lo]

theorem bipSq_hi :
    (M.bipSq p q).hi =
      (M.R.gen.iso (M.F.bipIso V W)).hom.pull (p.hi.prod q.hi) := by
  simp only [bipSq, Sq.seq_hi, Sq.epi_pull, Sq.prod_hi]

/-- Presentation of the tensor. -/
def tensorSq : Sq (M.bundle (V ⊗ₒ W)).gen (X ⊗ₒ Y) :=
  let i := (M.mulGen V W).symm
  (Sq.epi i.hom i.hom_epic).seq (p.tensor q)

theorem tensorSq_lo :
    (M.tensorSq p q).lo =
      (M.mulGen V W).hom.push (p.lo.tensor q.hi ⊔ p.hi.tensor q.lo) := by
  rw [IsoA.push_eq_pull]
  simp only [tensorSq, Sq.seq_lo, Sq.epi_pull, Sq.tensor_lo]
  rfl

theorem tensorSq_hi :
    (M.tensorSq p q).hi =
      (M.mulGen V W).hom.push (p.hi.tensor q.hi) := by
  rw [IsoA.push_eq_pull]
  simp only [tensorSq, Sq.seq_hi, Sq.epi_pull, Sq.tensor_hi]
  rfl

section

variable {A B : M.R.Bundle}
  {a : Sq (M.bundle V).gen A.gen} {b : Sq (M.bundle W).gen B.gen}
  (ha : (M.bundle V).form.Segment A.form a)
  (hb : (M.bundle W).form.Segment B.form b)

include ha hb

theorem segment_bipSq :
    (M.bundle (bip V W)).form.Segment (A.bip B).form (M.bipSq a b) := by
  rw [← Bundle.bip_form]
  refine Form.Segment.seq ((Form.segment_iso _).mpr ?_) (ha.bip hb)
  exact (M.R.reframe_gen_iso (M.F.bipIso V W)).trans (M.R.genForm_bip _ _)

theorem segment_tensorSq :
    (M.bundle (V ⊗ₒ W)).form.Segment (A.tensor B).form (M.tensorSq a b) := by
  rw [← Bundle.tensor_form]
  refine Form.Segment.seq ((Form.segment_iso _).mpr ?_) (ha.tensor hb)
  exact (M.R.reframe_gen_iso (M.F.mul V W).symm).trans (M.R.genForm_tensor _ _)

end

end

end OAI.NumberTheory.Langlands.WireSys.ArithModel
