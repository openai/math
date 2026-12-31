module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Intrinsic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.IsoMeasure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Fare
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowEquiv

/-! Point homeomorphism for matched categories. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {B' : Base} [B'.R.NeutralTensor] {T' : Tower B'} {M : T'.Level}


namespace Match
open WireSys.SubRightAct

variable {F : TFun L.H.C M.H.C} {z : L.Z ≃ₜ* M.Z} (h : Match F z)

include h in
lemma we : WindowEquiv F := ⟨h.equiv,h.rank,h.degree⟩

include h in
lemma fare : Gauge.Fare F.toAF 1 :=
  ⟨h.equiv.exact, fun _ => h.we.bundle _, h.rank,
   fun X => (h.degree X).trans (one_mul _).symm, fun X Y => ⟨F.mul X Y⟩⟩

def points : M.Pt ≃ₜ L.Pt where
  toFun x := ⟨h.we.points x, by
    rw [Point.isGeneric_iff, ← h.we.generic, h.we.points.injective.eq_iff,
      ← Point.isGeneric_iff]; exact x.ng⟩
  invFun x := ⟨h.we.points.symm x, by
    rw [Point.isGeneric_iff, ← h.we.points.injective.eq_iff,
      h.we.points.apply_symm_apply, h.we.generic, ← Point.isGeneric_iff]
    exact x.ng⟩
  left_inv x := Pt.injective (h.we.points.symm_apply_apply x.toPoint)
  right_inv x := Pt.injective (h.we.points.apply_symm_apply x.toPoint)
  continuous_toFun := Pt.embedding.isInducing.continuous_iff.mpr
    (h.we.points.continuous.comp Pt.continuous_toPoint)
  continuous_invFun := Pt.embedding.isInducing.continuous_iff.mpr
    (h.we.points.symm.continuous.comp Pt.continuous_toPoint)

lemma point (x X) : h.points x X = x (F X) := rfl

lemma folds [Grid L] [Grid M] [SecondCountableTopology L.K]
    (l : L.D.ActsPoint) (m : M.D.ActsPoint) : Folds h.points z.symm := by
  refine folds_iso _ _ (fun u => ?_) (fun u y => Pt.ext fun X => ?_)
  · rw [← h.time, z.apply_symm_apply]
  · rw [l.smul_apply, h.point, m.smul_apply, h.point]
    obtain ⟨e⟩ := h.action (z.symm u) X
    rw [z.apply_symm_apply] at e
    exact y.toPoint.iso e.symm

end Match
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
