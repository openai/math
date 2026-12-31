module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tail

import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Derivation
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.HeightFinal
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.ArithmeticGeometry.Langlands.FiltrationClosure
import OAI.ArithmeticGeometry.Langlands.WeilHeightClosure

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands GaloisReciprocity WeightMonodromy

open scoped Period.Canonical

attribute [local instance]
  _root_.OAI.NumberTheory.Langlands.BlochKato.geoAPI _root_.OAI.NumberTheory.Langlands.BlochKato.weightPurity weightFiltrationTheory
  Inverse.height weilHeightFacts

public theorem GaloisReciprocity.tail : Tail := by
  exact Frequency.tail_aux

end OAI.NumberTheory.Langlands
