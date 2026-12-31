module

public import OAI.NumberTheory.Langlands.Scald
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
import OAI.NumberTheory.Langlands.LatticeModifications.Simmer

/-! Two consequences of positive checks at base width. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer
noncomputable section

open PIT Supply Dust
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S}
variable {d : Podium B}
variable (t : Issuer d) (s : g.Shop)
variable (r : (t.script S).Record)


lemma signed_value [ChartKit]
    (char : d.Charter s) (ok : r.Sound) (names : r.tray.Names)
    {Y : Tokens} (fit : Y ⊆ r.tray.kit.tokens) :
    d.armor.B.rank (((t.millstone s r).book ()).v Y) =
      t.value s r (r.tray.cell Y) := by
  have v := (char.key t).shiny.valid r ok
  exact congrArg d.armor.B.rank
    ((Book.grade_spec (ChartKit.weaveBook names v.signed)).2.obj fit)

/-- Positive-year check, stated using the armor lamp. -/
def Vapors (w : {x : ℝ // 0 < x}) (f : Face) (vol : (Col → ℝ) → ℝ) (k ε : ℝ) : Prop :=
  ∃ δ η n, Checks r.tray.kit f r.scale ((t.millstone s r).book ())
    (d.armor.lamp w).cost vol k ε δ η n

namespace Vapors
variable {w : {x : ℝ // 0 < x}} {f : Face} {vol : (Col → ℝ) → ℝ} {k ε : ℝ}
variable {t s r} (c : t.Vapors s r w f vol k ε)
variable {Y : Tokens} {μ : Marker}
include c

lemma rank [ChartKit] (char : d.Charter s) (ok : r.Sound) (names : r.tray.Names)
    (test : TestWord f r.tray.kit k Y μ) :
    |t.value s r (r.tray.cell Y) / r.scale.unit μ - vol Y.widthR| ≤ ε := by
  obtain ⟨_,_,_,cks⟩ := c
  rw [← t.signed_value s r char ok names test.valid]
  exact cks.rank test

lemma steam (ge : 0 ≤ k) (pos : 0 < ε)
    (test : TestWord f r.tray.kit k Y μ) {v : t.Voucher s r} (ok : v.Valid Y) :
    |t.steam s r v Y w / r.scale.unit μ| ≤ 4 * ε := by
  obtain ⟨_,_,_,cks⟩ := c
  rw [Issuer.steam,abs_of_nonneg (div_nonneg (Bench.Eye.scald_nonneg ..) (r.scale.unit_pos _).le)]
  have e := Slip.boil (M := t.millstone s r) (i := ())
    (d.armor.lamp_good w) (d.armor.lamp_unit w) cks ge pos ok test
  rw [Lamp.damage,d.armor.lamp_ν,d.armor.lamp_ν] at e
  exact e

end Vapors
end
end OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer
