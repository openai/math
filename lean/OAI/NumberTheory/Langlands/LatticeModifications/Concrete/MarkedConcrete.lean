module

public import OAI.NumberTheory.Langlands.LatticeModifications.LoftOrientation

/-! Canonical MarkerOrientation. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
noncomputable section
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]
    [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E]

scoped instance markerOrientation : MarkerOrientation p k n E :=
  uBranch.canonical ..

end
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
