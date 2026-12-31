module

public import OAI.NumberTheory.Langlands.ParamFamily.Defs
public import OAI.NumberTheory.Langlands.ParamBasic
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.Pi

/-!
# Semiring structure on parameter families
-/

@[expose] public section
noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.ParamFamily

open Langlands

variable {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type*}
  [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]

def equiv : ParamFamily F W ≃
    ℕ × (∀ v, Param (W v × SU2)) × (∀ v : InfinitePlace F, Param (LocalWeil v.Comp)) where
  toFun P := (P.dim, P.finite, P.infinite)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : CommSemiring (ParamFamily F W) := equiv.commSemiring

variable (P Q : ParamFamily F W)

@[simp] lemma dim_zero : (0 : ParamFamily F W).dim = 0 := rfl

@[simp] lemma dim_one : (1 : ParamFamily F W).dim = 1 := rfl

@[simp] lemma dim_add : (P + Q).dim = P.dim + Q.dim := rfl

@[simp] lemma dim_mul : (P * Q).dim = P.dim * Q.dim := rfl

lemma dim_sum {ι : Type*} (s : Finset ι) (X : ι → ParamFamily F W) :
    (∑ i ∈ s, X i).dim = ∑ i ∈ s, (X i).dim := by
  classical
  induction s using Finset.induction_on <;> simp_all

lemma dim_prod {ι : Type*} (s : Finset ι) (X : ι → ParamFamily F W) :
    (∏ i ∈ s, X i).dim = ∏ i ∈ s, (X i).dim := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[simp] lemma finite_zero (v) : (0 : ParamFamily F W).finite v = 0 := rfl

@[simp] lemma finite_one (v) : (1 : ParamFamily F W).finite v = 1 := rfl

@[simp] lemma finite_add (v) : (P + Q).finite v = P.finite v + Q.finite v := rfl

@[simp] lemma finite_mul (v) : (P * Q).finite v = P.finite v * Q.finite v := rfl

lemma finite_sum {ι : Type*} (s : Finset ι) (X : ι → ParamFamily F W) (v) :
    (∑ i ∈ s, X i).finite v = ∑ i ∈ s, (X i).finite v := by
  classical
  induction s using Finset.induction_on <;> simp_all

lemma finite_prod {ι : Type*} (s : Finset ι) (X : ι → ParamFamily F W) (v) :
    (∏ i ∈ s, X i).finite v = ∏ i ∈ s, (X i).finite v := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[simp] lemma infinite_zero (v) : (0 : ParamFamily F W).infinite v = 0 := rfl

@[simp] lemma infinite_one (v) : (1 : ParamFamily F W).infinite v = 1 := rfl

@[simp] lemma infinite_add (v) : (P + Q).infinite v = P.infinite v + Q.infinite v := rfl

@[simp] lemma infinite_mul (v) : (P * Q).infinite v = P.infinite v * Q.infinite v := rfl

lemma infinite_sum {ι : Type*} (s : Finset ι) (X : ι → ParamFamily F W) (v) :
    (∑ i ∈ s, X i).infinite v = ∑ i ∈ s, (X i).infinite v := by
  classical
  induction s using Finset.induction_on <;> simp_all

lemma infinite_prod {ι : Type*} (s : Finset ι) (X : ι → ParamFamily F W) (v) :
    (∏ i ∈ s, X i).infinite v = ∏ i ∈ s, (X i).infinite v := by
  classical
  induction s using Finset.induction_on <;> simp_all

section Dual

variable [∀ v, ContinuousInv (W v)]

/-- Pointwise dual. -/
def dual : ParamFamily F W where
  dim := P.dim
  finite v := (P.finite v).dual
  infinite v := (P.infinite v).dual

@[simp] lemma dim_dual : P.dual.dim = P.dim := rfl

@[simp] lemma finite_dual (v) : P.dual.finite v = (P.finite v).dual := rfl

@[simp] lemma infinite_dual (v) : P.dual.infinite v = (P.infinite v).dual := rfl

@[simp] lemma dual_dual : P.dual.dual = P := by
  apply ParamFamily.ext <;> simp [funext_iff]

@[simp] lemma dual_zero : (0 : ParamFamily F W).dual = 0 := by
  apply ParamFamily.ext <;> simp [funext_iff]

@[simp] lemma dual_one : (1 : ParamFamily F W).dual = 1 := by
  apply ParamFamily.ext <;> simp [funext_iff]

@[simp] lemma dual_add : (P + Q).dual = P.dual + Q.dual := by
  apply ParamFamily.ext <;> simp [funext_iff]

@[simp] lemma dual_mul : (P * Q).dual = P.dual * Q.dual := by
  apply ParamFamily.ext <;> simp [funext_iff]

end Dual

namespace CompatibleDim

variable {P Q}

lemma zero : (0 : ParamFamily F W).CompatibleDim := by constructor <;> simp

lemma one : (1 : ParamFamily F W).CompatibleDim := by constructor <;> simp

lemma add (hP : P.CompatibleDim) (hQ : Q.CompatibleDim) : (P + Q).CompatibleDim where
  finite v := by simp [hP.finite, hQ.finite]
  infinite v := by simp [hP.infinite, hQ.infinite]

lemma mul (hP : P.CompatibleDim) (hQ : Q.CompatibleDim) : (P * Q).CompatibleDim where
  finite v := by simp [hP.finite, hQ.finite]
  infinite v := by simp [hP.infinite, hQ.infinite]

lemma dual [∀ v, ContinuousInv (W v)] (hP : P.CompatibleDim) : P.dual.CompatibleDim where
  finite v := by simp [hP.finite]
  infinite v := by simp [hP.infinite]

end CompatibleDim
end OAI.NumberTheory.Langlands.ParamFamily
