module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Seed
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Oxide.Layers
import OAI.NumberTheory.Langlands.UnitDecay

/-!
# Corona completion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Oxide

variable (s : Oxide L)


lemma coeff_le (i : Mode L) (q) : ‖s.coeff i q‖ ≤ 1 := i.coeff_bound (s.joint q)

open IsPolyDensity in
theorem complete [Primer] [SignedTheory] :
    ∃ k : Corona L, k.toOxide = s := by
  apply s.corona
  intro i _
  obtain ⟨μ,C,_,hrep,hg⟩ := SignedTheory.signed s.sparse
    (fun q _ => s.coeff_le i q) one_pos (s.packed i).1 (s.packed i).2
  have hpoly : IsPolyDensity (fun t : ℝ => C * (1 + t^2)) :=
    .mul (.const _) (.add (.const _) (.pow .id _))
  have := hg.hasTemperateGrowth
  exact ⟨_,_, hrep.signed hpoly,null_weight _⟩

end Oxide

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
