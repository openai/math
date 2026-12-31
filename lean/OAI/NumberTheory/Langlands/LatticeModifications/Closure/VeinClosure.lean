module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vein
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recombine
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.ProperDescentClosure

/-! # Recombination closure -/

public theorem OAI.NumberTheory.Langlands.LatticeModifications.Closure.veinMixLaw : Wall.VeinMixLaw := by
  exact Wall.veinMixLaw_of AG.chartedAPI (fun k _ => AG.properDescent k)
