module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs

/-!
# Rich hearts
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fid

open scoped Ac

/-- Split coefficients. -/
structure Rich (H : Heart) : Prop where
  split {X Y : H.C} (f : Mor X Y) : f.Epic → ∃ g, g ≫ₐ f = aid _
  attains (r : ℝ) : 0 ≤ r → ∃ X, len H.C X = r
  iso {X Y : H.C} : len H.C X = len H.C Y → Nonempty (IsoA X Y)

end OAI.NumberTheory.Langlands.LatticeModifications.Fid
