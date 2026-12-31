module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Average
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Lamp

/-! Globe prices, extending Warden's `Model.lamp`. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Globe
open Wall Campaign

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {Q : Shape (l.roster B)}
  {O : Layer Q} {T : Trait Q} (g : l.Globe B)

@[expose] public def lamp (M : Model O T) (r : Reading g.setting O)
    (t : unitBall l.field.K) (C : Scene Q l.field)
    (crop : M.farm.Crop) : Statute M.farm C g.plaques where
  crop := crop
  depth := -Real.log ‖t‖
  post := M.post r t C
  pass := M.accepts r t C

public lemma price_weight [HaveLocale] :
    g.setting.weight g.trace = priceIndex :=
  funext g.weight_eq

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Globe
