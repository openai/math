module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Conjugate
public import OAI.NumberTheory.Langlands.Period.Closure

import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.ConjugateArithmetic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Closure
import OAI.ArithmeticGeometry.Langlands.GlobalClosure
import OAI.ArithmeticGeometry.Langlands.LocalFinal
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.GlobalReciprocityClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.LAG.CompactClosure

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open ArithmeticGeometry.Langlands

open scoped Period.Canonical
open scoped Geo.Canonical LocalWD.Canonical

public theorem conjugationSigns_proof : ConjugationSigns := by
  have := LAG.compactAPI
  have := localReciprocity
  have := globalReciprocity
  have := localAvatar
  have := avatarAPI
  exact @conjugationSigns _ _ spectra realLineParity

end OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks
