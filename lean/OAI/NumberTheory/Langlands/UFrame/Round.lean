module

public import OAI.NumberTheory.Langlands.UFrame.Hyper
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Pointwise floor, ceiling and casts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame
variable {I : Type*} (U : UFrame I)

def Germ.floor {U : UFrame I} : U.H ℝ → U.H ℤ := U.map fun _ x => ⌊x⌋

@[ultra_rule]
lemma cls_floor (x : I → ℝ) :
    (U.cls x).floor = U.cls fun i => ⌊x i⌋ := rfl

@[simp]
lemma std_floor (x : ℝ) : U.std ⌊x⌋ = (U.std x).floor := rfl

def Germ.ceil {U : UFrame I} : U.H ℝ → U.H ℤ := U.map fun _ x => ⌈x⌉

@[ultra_rule]
lemma cls_ceil (x : I → ℝ) :
    (U.cls x).ceil = U.cls fun i => ⌈x i⌉ := rfl

@[simp]
lemma std_ceil (x : ℝ) : U.std ⌈x⌉ = (U.std x).ceil := rfl

def Germ.nfloor {U : UFrame I} : U.H ℝ → U.H ℕ := U.map fun _ x => ⌊x⌋₊

@[ultra_rule]
lemma cls_nfloor (x : I → ℝ) :
    (U.cls x).nfloor = U.cls fun i => ⌊x i⌋₊ := rfl

@[simp]
lemma std_nfloor (x : ℝ) : U.std ⌊x⌋₊ = (U.std x).nfloor := rfl

def Germ.nceil {U : UFrame I} : U.H ℝ → U.H ℕ := U.map fun _ x => ⌈x⌉₊

@[ultra_rule]
lemma cls_nceil (x : I → ℝ) :
    (U.cls x).nceil = U.cls fun i => ⌈x i⌉₊ := rfl

@[simp]
lemma std_nceil (x : ℝ) : U.std ⌈x⌉₊ = (U.std x).nceil := rfl

def Germ.natInt {U : UFrame I} : U.H ℕ → U.H ℤ := U.map fun _ x => (x : ℤ)

@[ultra_rule]
lemma cls_natInt (x : I → ℕ) :
    (U.cls x).natInt = U.cls fun i => (x i : ℤ) := rfl

@[simp]
lemma natInt_std (x : ℕ) : (U.std x).natInt = x := rfl

def Germ.natRat {U : UFrame I} : U.H ℕ → U.H ℚ := U.map fun _ x => (x : ℚ)

@[ultra_rule]
lemma cls_natRat (x : I → ℕ) :
    (U.cls x).natRat = U.cls fun i => (x i : ℚ) := rfl

@[simp]
lemma natRat_std (x : ℕ) : (U.std x).natRat = x := rfl

def Germ.intRat {U : UFrame I} : U.H ℤ → U.H ℚ := U.map fun _ x => (x : ℚ)

@[ultra_rule]
lemma cls_intRat (x : I → ℤ) :
    (U.cls x).intRat = U.cls fun i => (x i : ℚ) := rfl

@[simp]
lemma intRat_std (x : ℤ) : (U.std x).intRat = x := rfl

end OAI.NumberTheory.Langlands.UFrame
