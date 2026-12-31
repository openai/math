module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Charger
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Build.Motion
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Sands.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.InversionProof
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Sweep

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

public theorem charged : Charger := by
  have : Sands := Sands.proved
  have : Sweep := sweep
  have : Inversion := inversion
  constructor
  intro serre I U p K tensor T x m n r w vol z stitch weal Y β h front pays e k X app
  let stamp := z.y.scenery.stamp z.dst p.F
  obtain ⟨bd, iff⟩ := Inversion.test U (z.y.viewer z.dst) (Build.contexts stamp Y e h) X
    ((Build.ticks stitch weal).winds front pays e app)
  exact ⟨bd false, bd true, iff⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
