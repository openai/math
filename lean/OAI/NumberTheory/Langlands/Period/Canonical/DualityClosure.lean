module

public import OAI.NumberTheory.Langlands.DualityAPI
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.Duality.Steps
import OAI.NumberTheory.Langlands.Duality.LocalP.Inputs
import OAI.NumberTheory.Langlands.Period.MonodromyClosure
import OAI.GroupTheory.Langlands.GC.GlobalClosure

/-! Closing global Bloch–Kato duality. Heavy imports; only use in Closure modules. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Canonical

open ArithmeticGeometry.Langlands GroupTheory.Langlands

public scoped instance globalBK : GlobalBK := by
  have := GC.globalPT
  have := Duality.LocalP.inputs
  have : Duality.LocalP.PotOfDR := by
    constructor
    intro p _ K _ _ _ h X _ d
    let a := pClosure K p h
    have hf := a.finite_of_padic (isometry_pClosure K p h)
    exact (d h).potSt (a.isOpen_range hf) a.galMap.continuous
  have := Duality.LocalP.local_rational
  have := Duality.steps
  exact Duality.globalBK

end OAI.NumberTheory.Langlands.Period.Canonical
