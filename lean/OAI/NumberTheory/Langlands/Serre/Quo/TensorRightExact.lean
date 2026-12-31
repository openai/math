module

public import OAI.NumberTheory.Langlands.Serre.Tensor
public import OAI.NumberTheory.Langlands.TensorSb

/-! # Right exactness of tensor descends -/

public section

namespace OAI.NumberTheory.Langlands.Serre.Quo

variable {C : Ac} [Abel C] [SemTensor C] {S : Serre C}
variable (Q : S.Quo) (h : S.Monoidal)

theorem tensorRightExact [TensorRightExact C] :
    letI := Q.semTensor h
    TensorRightExact Q.cat :=
  letI := Q.semTensor h
  ⟨fun X => (Q.rightExact_iff _).mpr
      (((tLeft_rightExact (Q.repr X)).seq Q.exact.rightExact).of_iso (Q.tLeftIso h _)),
    fun Y => (Q.rightExact_iff _).mpr
      (((tRight_rightExact (Q.repr Y)).seq Q.exact.rightExact).of_iso (Q.tRightIso h _))⟩

end OAI.NumberTheory.Langlands.Serre.Quo
