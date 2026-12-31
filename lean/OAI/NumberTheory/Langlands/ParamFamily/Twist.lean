module

public import OAI.NumberTheory.Langlands.ParamFamily.Basic
public import OAI.NumberTheory.Langlands.FiniteTime
public import OAI.NumberTheory.Langlands.LocalWeil.ArchTime
public import OAI.NumberTheory.Langlands.ParamTwist

/-!
# Twist by the time character
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ParamFamily

variable {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type*}
  [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
  [∀ v, WeilDegree (W v)]

variable (P Q : ParamFamily F W) (s t : ℂ)

/-- Pointwise time twist. With geometric convention, shifts L-functions by s. -/
def twist : ParamFamily F W where
  dim := P.dim
  finite v := (P.finite v).twist s
  infinite v := (P.infinite v).twist s

@[simp] lemma finite_twist (v) : (P.twist s).finite v = (P.finite v).twist s := rfl

@[simp] lemma infinite_twist (v) : (P.twist s).infinite v = (P.infinite v).twist s := rfl

@[simp] lemma dim_twist : (P.twist s).dim = P.dim := rfl

lemma CompatibleDim.twist {P : ParamFamily F W} (h : P.CompatibleDim) :
    (P.twist s).CompatibleDim where
  finite v := by simp [h.finite]
  infinite v := by simp [h.infinite]

@[simp] lemma twist_zero : P.twist 0 = P := by
  apply ParamFamily.ext <;> simp [funext_iff]

@[simp] lemma zero_twist : (0 : ParamFamily F W).twist s = 0 := by
  apply ParamFamily.ext <;> simp [funext_iff]

@[simp] lemma twist_twist : (P.twist s).twist t = P.twist (s + t) := by
  apply ParamFamily.ext <;> simp [funext_iff]

@[simp] lemma add_twist : (P + Q).twist s = P.twist s + Q.twist s := by
  apply ParamFamily.ext <;> simp [funext_iff]

@[simp] lemma dual_twist : (P.twist s).dual = P.dual.twist (-s) := by
  apply ParamFamily.ext <;> simp [funext_iff]

lemma twist_mul_twist : P.twist s * Q.twist t = (P * Q).twist (s + t) := by
  apply ParamFamily.ext <;> simp [funext_iff, Param.twist_mul_twist]

lemma twist_mul : P.twist s * Q = (P * Q).twist s := by
  simpa using twist_mul_twist P Q s 0

lemma mul_twist : P * Q.twist s = (P * Q).twist s := by
  simpa using twist_mul_twist P Q 0 s

end OAI.NumberTheory.Langlands.ParamFamily
