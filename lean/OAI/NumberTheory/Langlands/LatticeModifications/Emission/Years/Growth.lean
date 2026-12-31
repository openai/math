module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeLow

/-!
# Comparable layouts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type}
variable {S : Theme I}

namespace Years

/-- Configuration for forward transport between two same-station layouts. -/
structure Growth (x : Years K S) (U : UFrame I) (a b : x.Layouts) : Prop where
  roles : ∀ᶠ i in U.f, (a i).rolesSeed ⊆ (b i).rolesSeed
  region : ∀ᶠ i in U.f, (a i).regionSeed ≤ (b i).regionSeed
  common : ManyRoles U (fun i => (a i).rolesTest ∩ (b i).rolesTest)

/-- Seed roles unchanged; although `b` is larger, permits
a reverse movement pushing supports around. -/
structure Shrinkage (x : Years K S) (U : UFrame I) (a b : x.Layouts) :
    Prop extends x.Growth U a b where
  back : ∀ᶠ i in U.f, (b i).rolesSeed ⊆ (a i).rolesSeed

/-- Backward motion datum: push large seed region into small. -/
def FitsBack (x : Years K S) (U : UFrame I) (a b : x.Layouts)
    (ν : ∀ i, (x i).bench.S.Move) : Prop :=
  ∀ᶠ i in U.f, (x i).bench.S.act (ν i) (b i).regionSeed ≤ (a i).regionSeed

/-- The original layout. Resizing to this returns the original Years by definition. -/
abbrev asWorn (x : Years K S) : x.Layouts :=
  fun i => ⟨(x i).rolesSeed, (x i).rolesTest, (x i).regionSeed, (x i).regionTest⟩

end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
