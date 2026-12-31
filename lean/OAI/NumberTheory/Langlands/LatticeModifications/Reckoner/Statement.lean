module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Accounts
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Cashier
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Slat.Slats
public import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Recipe

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open scoped Ac WindowOp
open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Dust

set_option autoImplicit false

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {d : Podium B} (t : Issuer d) (b : d.R.Back)
variable {g : Foundry B S} (s : g.Shop) (r : (B.script S t.sys).Record)

local notation "J" => d.speaker b
local notation "χ" => s.chart t.tailor r
local notation "ψ" => Chart.map (χ) (J)
local notation "Y" => r.tray.badges

attribute [local instance] Podium.minusQ

/-- Reader. At the *very* Issuer Deck used on the stage.
In addition to Cashier and Accounts, explicit physical recipe.
And fresh joint pair multipliers, on physical windows themselves. -/
structure PaidOut : Prop where
  cashed : Cashed t b s r
  accounts : Accounts (χ) (J)
  valid : (ψ).Valid Y
  strict (c : Cell Badge) : c.Fits Y →
    Strict ((ψ).weave.inc c) ((ψ).weave.retract c) (((ψ).mill.cell c).d)
  light : (ψ).mill.Light Slat.size Y
  fresh : TokensMS.Fresh (ψ).mill Y Slat.size
  spins : ∀ H, H ⊆ (Y).powerset → ∀ j ∈ H, Slat.Pulses (pairSpin (ψ).mill H j)

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
