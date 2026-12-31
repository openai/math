module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSignet
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Dye
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallReservoir

/-!
The economic core of an approved geography, over a diadem.
`Crown` records the generic era birth data (surface geometry & epoch).
`Census` is the approval/authority parameter. It lets consumers
work with just the guarantees they need. Supply/coherence
(ultimately, a *common* census and its guarantees) proven separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I]
  {g : Rise l I}

structure Crown (D : Diadem g) where
  opens : D.Opens
  epoch : D.A.Epoch
  «on» : D.Rig → Prop
  nonempty : ∃ X, «on» X
  up {X Y} : «on» X → X ≤ Y → «on» Y
  ordinary : g.Ordinary → ∀ X, «on» X
  dye (X : D.Rig) : «on» X → g.Dye X.farm
  valid (X h) : (dye X h).Valid
  compat {X Y : D.Rig} (a : X.Arrow Y) (hX hY) :
    dye Y hY = (dye X hX).pull a.farmMap

variable {D : Diadem g}

namespace Crown

variable (k : Crown D)

abbrev price (X h) := (k.dye X h).price

abbrev crop (X : D.Rig) : X.farm.Crop := k.epoch.ledger.crop X

lemma crop_honest (X : D.Rig) : (k.crop X).Honest := k.epoch.paid.honest X

lemma crop_dim (X : D.Rig) : (k.crop X).dim = (g.shape g.base).dim := k.epoch.paid.dim X

lemma gross_hrz (X : D.Rig) (w) :
    (k.crop X).gross (X.farm.hrz w) = (g.shape g.base).volume w := k.epoch.gross X w

include k in
lemma day (X : D.Rig) : X.farm.Day (g.shape g.base).dim := k.epoch.armed.policy.day X

end Crown

def Diadem.High (D : Diadem g) (m : Threshold) : Prop :=
  ∀ s, m (g.shape s) ≤ D.floor

structure Census where
  min : Threshold
  accept {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I}
    {D : Diadem g} : Crown D → Prop

structure Census.Basic (c : Census) : Prop where
  issue {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I}
    (D : Diadem g) : D.Opens → D.High c.min → ∃ k : Crown D, c.accept k
  high {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I}
    {D : Diadem g} {k : Crown D} : c.accept k → D.High c.min

end OAI.NumberTheory.Langlands.LatticeModifications
