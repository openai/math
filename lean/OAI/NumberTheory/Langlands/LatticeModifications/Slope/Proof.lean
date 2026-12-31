module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.API
import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Grid
import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Torus

/-!
# The box slope inequalities

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

theorem kit : Kit := by
  intro α X Y K _ _ _ _ P p hp
  exact {
    concave := concave hp
    shell _ full _ hd := shell hp full hd
    grid _ comp full _ hd := grid hp comp full hd
    torus _ comp full _ hd := torus hp comp full hd
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
