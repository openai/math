module

public import OAI.NumberTheory.Langlands.ParamFamily.Euler
public import OAI.NumberTheory.Langlands.ParamFamily.Basic
import OAI.NumberTheory.Langlands.Param.Unitary

public section

namespace OAI.NumberTheory.Langlands.ParamFamily.Unitary

variable {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type*}
  [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
  {P Q : ParamFamily F W}

lemma zero : (0 : ParamFamily F W).Unitary := by constructor <;> simp

lemma one : (1 : ParamFamily F W).Unitary := by constructor <;> simp

lemma add (hP : P.Unitary) (hQ : Q.Unitary) : (P + Q).Unitary where
  finite v := (hP.finite v).add (hQ.finite v)
  infinite v := (hP.infinite v).add (hQ.infinite v)

lemma mul (hP : P.Unitary) (hQ : Q.Unitary) : (P * Q).Unitary where
  finite v := (hP.finite v).mul (hQ.finite v)
  infinite v := (hP.infinite v).mul (hQ.infinite v)

lemma dual [∀ v, ContinuousInv (W v)] (hP : P.Unitary) : P.dual.Unitary where
  finite v := (hP.finite v).dual
  infinite v := (hP.infinite v).dual

end OAI.NumberTheory.Langlands.ParamFamily.Unitary
