module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Specialization inputs to bracket and extraction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open ArithmeticIntersections

class SideAPI : Prop where
  lft {R : Arith} {v : R.Place} (z : Arith.Specialization v) [z.Good] (l u : ℝ)
    (A C : R.Bundle) (X : A.Cut) :
      z.sp l u (A.tensor C) (X.tensor ⊤) = v.lft l u A C (z.sp l u A X)
  rgt {R : Arith} {v : R.Place} (z : Arith.Specialization v) [z.Good] (l u : ℝ)
    (A C : R.Bundle) (X : C.Cut) :
      z.sp l u (A.tensor C) (.tensor ⊤ X) = v.rgt l u A C (z.sp l u C X)

def gapAt {R : Arith} (v : R.Place) (l u : ℝ) (A : R.Bundle) (X Y : A.Cut) : ℝ :=
  gap (v.canSpec.sp l u A X) (v.canSpec.sp l u A Y)

class GroupGapAPI : Prop where
  split (B : Base) [B.Valid] (p : Nat.Primes) (F : LField)
    [Fintype {v : FinPlace F // v.p = p}] (l u : ℝ) (A : B.R.Bundle) (X Y : A.Cut) :
      gapAt (B.prime p) l u A X Y =
        ∑ v : {v : FinPlace F // v.p = p}, gapAt (B.place F v.val.toPlace) l u A X Y

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
