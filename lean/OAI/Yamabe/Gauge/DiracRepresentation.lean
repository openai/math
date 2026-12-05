module
public import OAI.Yamabe.Monopole.SpinGaugeAdjoint
public import OAI.Yamabe.Dirac.DirectSumDef
public import OAI.Yamabe.Dirac.Matter
public import OAI.Yamabe.AntiSelfDual.DiracBlock
public import OAI.Yamabe.Manifolds.Gram.Basic

namespace OAI

/-!
# The Dirac representation for augmented gauge-fixed equations
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Dirac

abbrev AugmentedDomain := AntiSelfDual.Source GaugeAlgebra × Spinor
abbrev AugmentedTarget := AntiSelfDual.Target GaugeAlgebra × Spinor

/-- Anti-self-dual Dirac representation twisted by gauge adjoint. -/
@[implicit_reducible]
def asdSymbol : CliffordPair SpinGaugeGroup.rotRep (AntiSelfDual.Source GaugeAlgebra)
    (AntiSelfDual.Target GaugeAlgebra) :=
  AntiSelfDual.block SpinGaugeGroup.rot SpinGaugeGroup.adGauge (Gram.std GaugeAlgebra) (IsGram.std GaugeAlgebra) SpinGaugeGroup.inner_adGauge

/-- Its negative-gradient slice. Formal adjoint gives Coulomb row. -/
@[implicit_reducible]
def gradientSymbol : CliffordAction SpinGaugeGroup.rotRep GaugeAlgebra
    (AntiSelfDual.Source GaugeAlgebra) :=
  AntiSelfDual.gradBlock SpinGaugeGroup.rot SpinGaugeGroup.adGauge (Gram.std GaugeAlgebra) (IsGram.std GaugeAlgebra) SpinGaugeGroup.inner_adGauge

/-- The full Dirac representation: anti-self-dual plus matter. -/
@[implicit_reducible]
def fullSymbol : CliffordPair SpinGaugeGroup.rotRep AugmentedDomain AugmentedTarget :=
  asdSymbol.prod spinorCliffordPair

end Yamabe.Gauge

end

end

end OAI
