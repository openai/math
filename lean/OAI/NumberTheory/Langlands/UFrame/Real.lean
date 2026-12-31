module

public import OAI.NumberTheory.Langlands.UFrame.Hyper
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hyperreal exponential, log and square root

Powers are also available with both internal and external real exponent.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} (U : UFrame I)

/-- Exponential. -/
def Germ.exp {U : UFrame I} : U.H ℝ → U.H ℝ := U.map fun _ => Real.exp

@[ultra_rule]
lemma cls_exp (x : I → ℝ) :
    (U.cls x).exp = U.cls fun i => Real.exp (x i) := rfl

@[simp]
lemma std_exp (a : ℝ) :
    U.std (Real.exp a) = (U.std a).exp := rfl

/-- Natural logarithm. -/
def Germ.log {U : UFrame I} : U.H ℝ → U.H ℝ := U.map fun _ => Real.log

@[ultra_rule]
lemma cls_log (x : I → ℝ) :
    (U.cls x).log = U.cls fun i => Real.log (x i) := rfl

@[simp]
lemma std_log (a : ℝ) :
    U.std (Real.log a) = (U.std a).log := rfl

/-- Square root. -/
def Germ.sqrt {U : UFrame I} : U.H ℝ → U.H ℝ := U.map fun _ => Real.sqrt

@[ultra_rule]
lemma cls_sqrt (x : I → ℝ) :
    (U.cls x).sqrt = U.cls fun i => Real.sqrt (x i) := rfl

@[simp]
lemma std_sqrt (a : ℝ) :
    U.std (Real.sqrt a) = (U.std a).sqrt := rfl

end OAI.NumberTheory.Langlands.UFrame
