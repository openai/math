module

public import OAI.NumberTheory.ShaAV.Twist.AV


public section
namespace SAV
open OAI.NumberTheory.ShaFiniteness

class NoBad : Prop where
  ok (X : AV) (F : Amb) [NumberField F] (h : X.Defined F) : ¬ (X.auto h).Unbounded

end SAV
