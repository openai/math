module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry

/-!
# Horizontal attire

With respect to any supplied shop. Syntax.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {b : ChartBook Ω} {M : PackOn b B.N.op} [Reamp.{0}]
  {g : Foundry B S} {W : WireSys B.N} (d : RankDress W.op M)
  (seed test : Ω.Region)

def tailor : Tailor W where
  a := d.armor
  wire := d.expand
  seed := seed
  test := test
  special _ := d.special

abbrev actor (s : g.Shop) := (d.tailor seed test).actor s

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
