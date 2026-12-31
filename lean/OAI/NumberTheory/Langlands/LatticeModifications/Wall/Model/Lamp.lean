module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Statute

/-!
# The physical Lamp statute
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Campaign Wall

namespace Wall.Model

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {Q : Shape (l.roster B)}
  {O : Layer Q} {T : Trait Q}

def lamp (M : Model O T) (r : Reading (l.setting B) O)
    (t : unitBall l.field.K) (C : Scene Q l.field)
    (crop : M.farm.Crop) : Statute M.farm C where
  crop := crop
  depth := -Real.log ‖t‖
  post := M.post r t C
  pass := M.accepts r t C

end Wall.Model
end OAI.NumberTheory.Langlands.LatticeModifications
