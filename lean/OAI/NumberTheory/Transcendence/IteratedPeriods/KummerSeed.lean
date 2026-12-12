module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLineLift
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MovingFrameTransversality
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ArithmeticLineVariation
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Kummer variations for jet generation

The Kummer variation is split at its central section, with a specified cyclic
Tate vector and a logarithmic moving frame. Its étale action at the central
section is given by the cyclotomic character.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups Filter Topology

variable {ι : Type} [Fintype ι]

structure KummerSeed (x : ι → ℂ) where
  base : PuncturedLineFamily x
  variation : ArithmeticLineVariation base (Fin 2)
  hasLift : variation.toPuncturedLineVariation.HasPolarizedLift
  cyclicOrder_eq_zero : variation.q = 0
  cyclicVector_eq : variation.cyclicTateVector = Pi.single 0 1
  weight_eq : variation.wt = fun i => 2 * i.val
  hodgeAction (y t) : (variation.hod y 0 t).val =
    diagonal ![1, hodgeChar (-1,-1) t]
  galoisAction (y σ) : (variation.deck y σ).val =
    diagonal ![1, (cyclotomicCharacter ℂ 2 σ).val]
  aux_eq : variation.aux = {fun _ => -1}
  logScale : ℂ
  logScale_ne_zero : logScale ≠ 0
  chart : FilteredFrameFamily ℂ (Fin 2)
  degree_eq : chart.degree = Fin.val
  matrix (z) : chart.mat z = !![1,0; logScale * Complex.log (1+z),1]
  transverse : chart.Transverse 0
  realizes : ∀ᶠ z in 𝓝 0, ∀ y,
    FrameRealizesFiltration (chart.frame z) (variation.hodgeFiltration y (Path.segment 0 z).toContinuousMap)

class KummerSeedSupply : Prop where
  exists_seed {ι : Type} [Fintype ι] (x : ι → ℂ) : Nonempty (KummerSeed x)

end OAI.NumberTheory.Transcendence.IteratedPeriods
