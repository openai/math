module

public import OAI.NumberTheory.Langlands.Param.FiniteDefs
public import OAI.NumberTheory.Langlands.MerUnits.LocalFinite

/-!
# Finite local L-factor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open WeilDegree

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  (P : Param (W × SU2))

/-- Local L-factor. -/
def L : MerUnits := MerUnits.ofRoots (q W) P.eulerRoots

theorem ord_L (s : ℂ) : P.L.ord s = -(P.eulerRoots.count ((q W : ℂ) ^ s) : ℤ) :=
  MerUnits.ord_ofRoots one_lt_q _ _

end OAI.NumberTheory.Langlands.Param
