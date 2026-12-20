module

public import OAI.NumberTheory.HeckeWeil.AR.Scores

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR
universe u

/-- Witness to existence of a geometry of flags on L. -/
structure HasFlags (L : Type u) [RankLat L] where
  X : Type u
  [cone : BTCone X]
  cut : X → ℝ → L
  ind : L → X
  reads : ReadsCuts cut ind

class FlagTheory : Prop extends CutAPI.{u}, DisplAPI.{u}, ScoreAPI.{u} where
  has (L : Type u) [RankLat L] : Nonempty (HasFlags L)

/-- Type-indexed synonym (delays universe instantiation). Usually it suffices to
assume `[FlagTheory.{u}]` in downstream proofs. -/
class FTh (X : Type u) : Prop where
  theory : FlagTheory.{u}

instance (X : Type u) [FlagTheory.{u}] : FTh X := ⟨inferInstance⟩

variable (L : Type u) [RankLat L] [FTh L]

theorem hasFlags_nonempty : Nonempty (HasFlags L) :=
  (FTh.theory L).has L

/-- The cone of flags on L. `Obj (F L)` is definitionally L. -/
def F : Type u := (hasFlags_nonempty L).some.X

attribute [local instance] HasFlags.cone in
instance : Flags (F L) := (hasFlags_nonempty L).some.reads.toFlags

lemma obj_F : Obj (F L) = L := rfl

lemma rate_F : rate (F L) = total L := by
  let := FTh.theory L
  exact (total_obj (X := F L)).symm

variable {L}

/-- Shorthand `ind (X := F L)`. -/
abbrev indic (U : L) : F L := ind U

end OAI.NumberTheory.ShaFiniteness
