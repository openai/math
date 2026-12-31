module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Shelter.VarietiesStatement
import OAI.NumberTheory.Langlands.WeightMonodromy.Shelter.Repackage
import OAI.NumberTheory.Langlands.WeightMonodromy.VarietiesFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.ReliableClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TextbookConstruction

/-! # Shelter: weight-monodromy for smooth proper varieties -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Shelter

open AlgebraicGeometry.Langlands.EtaleTheory
open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical LocalWD.Canonical

attribute [local instance] etaleCohomology Actual.finiteDimensionality

public theorem holds : Statement :=
  repackage textbook Charter.reliable weightForVarieties

end OAI.NumberTheory.Langlands.WeightMonodromy.Shelter
