module

public import OAI.NumberTheory.Langlands.Ribbon.Arith
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC

/-!
# API for `exist:ribbons` (Paper 1)
-/

public section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections

class Ribbon.API : Prop where
  exists_ribbon {R : Arith} {Λ : Cardinal} (h : R.EC Λ) : ∃ I : Ribbon R.B, I.Valid

theorem ArithmeticIntersections.Arith.EC.ribbon [Ribbon.API] {R : Arith} {Λ : Cardinal} (h : R.EC Λ) :
    ∃ I : Ribbon R.B, I.Valid :=
  Ribbon.API.exists_ribbon h
