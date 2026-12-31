module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Statement
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Column
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Signal
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Beater
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Kernel
import OAI.NumberTheory.Langlands.Length.Profile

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

theorem physical_pulses (z : d.R.Back)
    {X : FB d.R.C.op} {v : Spigot X} (h : Fire.Open Slat.size v) :
    Slat.Pulses v :=
  Slat.pulses (d.speaker z) h

theorem physical (cashier : Cashed t b s r)
    (light : (χ).mill.Light d.armor.B.rank Y)
    (fresh : TokensMS.Fresh (χ).mill Y d.armor.B.rank) :
    PaidOut t b s r := by
  have acc := accounts (χ) (J)
  have v := chart_valid (χ) (J) cashier.valid
  have f : TokensMS.Fresh (ψ).mill Y Slat.size := by
    intro H sub j hj
    change Fire.Open _ (pairSpin (ψ).mill H j)
    rw [acc.spin]
    exact post_open (signal b (fresh H sub j hj)) ((J).bipIso ..).hom_isIso
  have li : (ψ).mill.Light Slat.size Y := fun H sub =>
    (price b _).trans (light H sub)
  refine ⟨cashier, acc, v, ?_, li, f,
      fun H sub j hj => physical_pulses b (f H sub j hj)⟩
  intro c hc
  obtain ⟨u,r',hu,hr,e,-,sq,-⟩ := acc.column c
  exact (cashier.strict c hc).transfer (e.trans (Mor.aid_seq _).symm)
    sq (Mor.IsIso.aid _) hu hr (v.signed.split hc)

omit [GenericKit] [Wires.ExtensionKit] in
theorem Slat.rank_length {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    (w : ℝ) (x : Slat C w) :
    len C (Slat.bare x) = max w 0 * Slat.rank x :=
  (Slat.flat x).len_eq

theorem passiveSupply (key : t.tailor.Key s) (X : d.armor.B.N) :
    ∃ v : Spigot X, Fire.Open d.armor.B.rank v ∧ Slat.Pulses (v.map (J).toSTFun) :=
  let ⟨v,h⟩ := supply_open key.shiny.supply X
  ⟨v, h, physical_pulses b (signal b h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
