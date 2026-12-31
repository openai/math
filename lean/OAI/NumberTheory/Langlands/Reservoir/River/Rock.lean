module
public import OAI.NumberTheory.Langlands.Wires.Lattice
public import OAI.NumberTheory.Langlands.Reservoir.River

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

namespace River
open LatticeModifications Bench Filter
variable {I : Type} (R : River I) (U : UFrame I)

abbrev IsPeriod {a b : R.thread U} (g : Mor a b) (d : ℝ) :=
  ∀ᶠ i in U.f, (R.P i).W.Period
    ((R.P i).W.wire.map ((fiber U R.bench i).map g)) d

structure Rock {a b : R.thread U} (g : Mor a b) (d : ℝ) : Prop where
  wt₁ : Thread.wt a = 1
  wt₂ : Thread.wt b = 1
  annual : R.IsPeriod U g d

end River
end OAI.NumberTheory.Langlands.Reservoir
