module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.ScreenSupply
public import OAI.NumberTheory.Langlands.LatticeModifications.StageAPI

/-!
# Slot supply for a fleet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open Rates
open scoped Ac

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}

def fleetScreen (f : Fleet R p) : Screen R p where
  admits D S V H Z b := f.has D ∧ ∃ q : Vocalist R p _, q.vox = D ∧ q.Valid ∧
    q.vocal.Lights q.choir S V H Z b

lemma lights_fleetScreen (f : Fleet R p) : f.Lights (fleetScreen f) :=
  fun h => h

open FieldSetup Cyc
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {a : S.QuakeShape}
  [PotentialLaw p.val] [Fr.API p] [Digit.ShellAPI]

universe u

lemma supply_fleet [StageAPI.{u}] (ok : S.OkLie) (hk : l.Kinematics) (law : l.FamilyLaw)
    (height : l.HeightLaws) {f : Fleet R p} (hf : f.Rigorous) :
    Supply.{u} (roster (fleetScreen f)) l a :=
  supply_screen ok hk law height (StageAPI.blade hf (lights_fleetScreen f))

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
