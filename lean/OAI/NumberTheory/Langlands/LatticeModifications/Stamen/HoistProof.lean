module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Hoist
import OAI.NumberTheory.Langlands.PayProof
import OAI.NumberTheory.Langlands.CatClimb
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-! # Cash kernel readout -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen

open Cuisine

public theorem hoist : Hoist := by
  constructor
  intro I M U p _ Z _ r x a μ ci rev z
  have : LengthComplete (bowl U p).C :=
    inferInstanceAs (LengthComplete (plank U p).cat)
  have av : Availability U p := U.ranked_climb (fun i => (p i).H.C)
  have h := rev.ker_eq (Recipe.total_assembly av rev z) z
  rw [inf_idem] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
