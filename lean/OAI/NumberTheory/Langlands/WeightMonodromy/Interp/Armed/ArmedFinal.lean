module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Cartridge
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Arsenal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bakery.BakeryFinal
import OAI.ArithmeticGeometry.Langlands.ZpMatRep.RedBoundsClosure
import OAI.NumberTheory.Langlands.PNT.SharpPrime
import OAI.NumberTheory.Langlands.GaloisReciprocity.SceneClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.BandProof

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open ArithmeticGeometry.Langlands GaloisReciprocity

open scoped Period.Canonical

/-- Closure for cartridge supply. -/
theorem Armed.proved : Armed := by
  let := haveScene
  let := ZpMatRep.redBounds
  let := PNT.sharpPrimeTheorem
  exact Arsenal.armed Tiles.Band.theorem_proved Bakery.proved

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
