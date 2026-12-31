module

public import OAI.NumberTheory.Langlands.WD.WDInd
public import OAI.NumberTheory.Langlands.WD.ClassDefs

/-!
# Induction of Weil–Deligne classes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD.Class

open WeilDegree

variable {k W W' : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W']

/-- Induced class. -/
def ind (x : Class k W) (f : W →* W') [f.range.FiniteIndex]
    (hf : Compatible f) (ho : IsOpenMap f) : Class k W' :=
  (x.out.ind f hf ho).cl

end OAI.NumberTheory.Langlands.WD.Class
