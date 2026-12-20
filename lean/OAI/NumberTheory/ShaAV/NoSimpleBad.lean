module

public import OAI.NumberTheory.ShaAV.Twist.AV
public import OAI.NumberTheory.ShaAV.Poincare.Simple
public import OAI.NumberTheory.ShaAV.Line.Standard

/-!
# Simple case of period boundedness

This is a restriction of `NoBad` to simple factors after re-embedding.
-/

public section
namespace SAV
open OAI.NumberTheory.ShaFiniteness

class NoSimpleBad : Prop where
  ok (X : AV) [X.Simple] [X.Standard] (F : Amb) [NumberField F] (h : X.Defined F) :
    ¬ (X.auto h).Unbounded

end SAV
