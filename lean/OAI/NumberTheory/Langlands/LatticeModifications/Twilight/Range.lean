module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Visitor
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.Outlook

/-!
# Outlook with invitations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]

namespace Visitor

abbrev pier (v : Visitor W T) (a : Watch W T) : Pier (B := W.bg) S (gal W T).unary where
  o := v.d.o
  l := v.l
  turn := (a.pier v.d).turn.comp ((gal W T).shift v.z)

theorem pier_plain (d : Dusk.Entry W T) (a : Watch W T) :
    (plain d).pier a = a.pier d := by
  suffices (a.pier d).turn.comp ((gal W T).shift 1) = (a.pier d).turn from
    congrArg (Pier.mk d.o d.l) this
  ext X x
  simp [WireSys.Emb.comp,Tower.Lock.shift]

abbrev row (v : Visitor W T) (a : Watch W T)
    (s : Style S) (x : Col → S.clock.Color) :
    Legation.Row (B := W.bg) S (gal W T).unary :=
  ⟨v.d.o,v.l,fun _ => s.a,(v.pier a).turn,s.near v.l x⟩

end Visitor

def Range [VelocityKit.{0}] (a : Watch W T) (wanted : Visitor W T → Prop) : Prop :=
  ∀ {D : Type} (z : D → Visitor W T), (∀ i, wanted (z i)) →
    ∃ b : Lookout (fun i => (z i).pier a), b.Ok

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
