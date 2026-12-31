module

public import OAI.NumberTheory.Langlands.UFrame.Algebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.Module.Field

/-!
# Hyperreals

We use `U.H ℝ` for the hyperreals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} (U : UFrame I)

instance : StdScalar ℝ := ⟨⟩

section
variable {X : I → Type*} [∀ i, Semiring (X i)] [∀ i, Algebra ℝ (X i)]

instance : Algebra ℝ (U.Germ X) where
  toSMul := inferInstance
  algebraMap :=
    { toFun := fun r => U.cls fun i => algebraMap ℝ (X i) r
      map_zero' := by ultra with i; exact map_zero _
      map_one' := by ultra with i; exact map_one _
      map_add' _ _ := by ultra with i; exact map_add _ _ _
      map_mul' _ _ := by ultra with i; exact map_mul _ _ _ }
  commutes' r x := by
    change U.cls _ * x = x * U.cls _
    ultra with i
    exact Algebra.commutes _ _
  smul_def' r x := by
    change r • x = U.cls _ * x
    ultra with i
    exact Algebra.smul_def _ _

@[ultra_rule]
lemma cls_algebraMap (r : ℝ) :
    algebraMap ℝ (U.Germ X) r = U.cls fun i => algebraMap ℝ (X i) r := rfl

@[simp]
lemma algebraMap_eq_std (r : ℝ) :
    algebraMap ℝ (U.H ℝ) r = U.std r := rfl

end

instance : IsStrictOrderedModule ℝ (U.H ℝ) where
  smul_lt_smul_of_pos_left := by
    intro a ha x y h
    ultra [h] with i hi
    exact mul_lt_mul_of_pos_left hi ha
  smul_lt_smul_of_pos_right := by
    intro x h a b ha
    ultra [h] with i hi
    exact mul_lt_mul_of_pos_right ha hi

lemma real_smul_eq (r : ℝ) (x : U.H ℝ) : r • x = U.std r * x :=
  Algebra.smul_def _ _

/-- Embedding into the hyperreals. -/
def Germ.natReal {U : UFrame I} : U.H ℕ → U.H ℝ := U.map fun _ => Nat.cast

@[ultra_rule]
lemma cls_natReal (x : I → ℕ) :
    (U.cls x).natReal = U.cls fun i => (x i : ℝ) := rfl

@[simp]
lemma natReal_std (a : ℕ) :
    (U.std a).natReal = a := rfl

/-- Embedding into the hyperreals. -/
def Germ.intReal {U : UFrame I} : U.H ℤ → U.H ℝ := U.map fun _ => Int.cast

@[ultra_rule]
lemma cls_intReal (x : I → ℤ) :
    (U.cls x).intReal = U.cls fun i => (x i : ℝ) := rfl

@[simp]
lemma intReal_std (a : ℤ) :
    (U.std a).intReal = a := rfl

/-- Embedding into the hyperreals. -/
def Germ.ratReal {U : UFrame I} : U.H ℚ → U.H ℝ := U.map fun _ => Rat.cast

@[ultra_rule]
lemma cls_ratReal (x : I → ℚ) :
    (U.cls x).ratReal = U.cls fun i => (x i : ℝ) := rfl

@[simp]
lemma ratReal_std (a : ℚ) :
    (U.std a).ratReal = a := rfl

end OAI.NumberTheory.Langlands.UFrame
