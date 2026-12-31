module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Lookout
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskPit

/-!
# Outlook for actual entries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch

open Twilight
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]

variable (a : Watch W T)

abbrev pier (d : Dusk.Entry W T) : Pier (B := W.bg) S (gal W T).unary where
  o := d.o
  l := d.l
  turn := (a.sheet d.donor).still.comp (gal W T).unarySub.incl

def Outlook [VelocityKit.{0}] : Prop :=
  ∀ {D : Type} (z : D → Dusk.Entry W T), ∃ b : Lookout (a.pier ∘ z), b.Ok

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch
