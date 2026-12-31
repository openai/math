module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Starlight.Fuel

/-!
# Starlight at a horizontal layer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture

open Pair.Illum

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X : WireSys B.N} [Reamp.{0}] [QLinear B.N.op]

variable (h : Hallway M g) (d : RankDress X.op M)

local notation "Y" => h.year (h.look d)

@[instance_reducible]
def Hallway.globe : Starlight where
  K := B.N.op
  H := d.m.cat
  T := Ω
  W := d.console.w
  sound := d.console.sound
  scale := d.console.scales
  t := d.m.wire
  tight := d.tight
  S := B.script S X
  gear := (Y).gear
  rolesSeed := (Y).rolesSeed
  rolesTest := (Y).rolesTest
  regionSeed := (Y).regionSeed
  regionTest := (Y).regionTest
  stampAux := (Y).stampAux

theorem Hallway.globe_y : (h.globe d).y = Y := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Couture
