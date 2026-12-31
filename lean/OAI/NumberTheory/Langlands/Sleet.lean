module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Thermal.Snow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Humidity
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day

/-! Actual row ash tends to zero in a sunny era. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer

open Supply Dust

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S}
variable {d : Podium B}
variable (t : Issuer d) (s : g.Shop)
variable (r : (t.script S).Record)

lemma ash_excess (w) (c : Cell Badge) :
    t.ash s r w c = Vacuum.excess (t.chart s r).weave (d.armor.lamp w).cost c := by
  have a := (d.armor.lamp_good w).ν_loss ((t.chart s r).mill.cell c).d
  rw [d.armor.lamp_ν,d.armor.lamp_unit,one_mul] at a
  exact congrArg (· - t.value s r c) a

lemma ash_nonneg {w} (char : d.Charter s) (ok : r.Sound)
    (names : r.tray.Names) {Y} (fit : Y ⊆ r.tray.kit.tokens) :
    0 ≤ t.ash s r w (r.tray.cell Y) := by
  rw [← (t.burn w char ok rfl (names.fits fit)).2.2.2]
  exact gap_nonneg ..

end OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

namespace Ember

open Timbral DayRights

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}


open Flares Yard Lander
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
variable (R : t.DayRights s l y H)


lemma sleet [Vacuum.SlimKit] [CableKit] (wide : x.Wide U) (h : x.Area f d)
    (k : x.PageOK m e d n) :
    Literal R U f n := by
  obtain ⟨vol,cinders,_⟩ := h.burst_sunlit R wide k.ok h.face h.burst.covers
  intro c ε pos
  have snow := cinders.toThermal.snow h.face h.unary c pos
  filter_upwards [snow] with v l Y μ test
  erw [abs_of_nonneg,div_le_iff₀ ((n.scale v).unit_pos μ),(localA R).ash_excess]
  · have test' : TestWord f ((x.deck d).tray v).kit c Y μ := k.tray v ▸ test
    rw [k.tray]
    exact l Y μ test'
  · exact div_nonneg ((localA R).ash_nonneg s (n v) R.mood.charter (k.sound _)
      (show (n.tray v).Names from k.tray v ▸ h.burst.valid.tray_names _) test.valid) ((n.scale v).unit_pos μ).le

end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
