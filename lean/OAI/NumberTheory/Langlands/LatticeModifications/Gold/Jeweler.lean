module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Satin
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Pawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Resize
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Crossbar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Bond

/-! # Two small-payment Guarantees in a Jubilee

`Jeweler`, given jurisdiction-to-work, produces
`Sparkles` at a Jubilee with staff; that gives

* `Sparkles.bond`: for P5, needs clearance (`Satin`) and
  a geometrical model of the actual unary cost to charge (`Pawn`).
* `Sparkles.crossbar`: exchange via gallery of ranges over submasks.
  Requires a valuation-slack condition (`Flash`), for the two actual fees,
  on links at all offsets in the submask. No clearance required.

P5 vertical detection / P4 chamber exchange.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open ArithmeticShtukas

open Clearance Mandate Wall Peak PIT Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Rees
section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {I : Type} {M : Machine I}

variable [Serre.Available.{0}]

structure Sparkles (j : Jubilee P) (r : Cab M P) (a : Staff M) : Prop where
  bond {D : Domain S.clock} {ps : PriceSheet D} {tc : TariffCard}
      {e : (j.H.counter false j.X).E} :
    Satin j.L ps tc → Pawn j.H j.Ω j.X e →
    ∀ {h : ℚ} (n : Window h) (sat : Qty),
      Glow.Bond (j.duo r a) (j.bourse r a) h n sat j.Ω e
  crossbar {h : ℚ} (n : Window h) (w : Bracket (j.port r a) (j.starboard r a))
      (x : (j.H.counter false j.X).Yaw) (y : (j.H.counter true j.Y).Yaw)
      (d : Bool) (b : Worth.Mask S) :
    w.left.yaw = 0 → w.right.yaw = 0 →
    Bracket.Open (j.duo r a) h (strike w x y false) →
    Bracket.Open (j.duo r a) h (strike w x y true) →
    Flash P.s (n : ℚ) (tune j.H false j.X x) (tune j.H true j.Y y) d
      (↑(j.Ω ⊓ b) : Set _) →
    Crossbar (j.bourse r a) w n x y d b

end

def Jeweler : Prop :=
  ∀ ⦃F : Type⦄ [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
    {I : Type} {M : Machine I} [Serre.Available.{0}]
    {r : Cab M P} {c : Census} {j : Jubilee P} {a : Staff M},
    j.Wages r c a → Sparkles j r a

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
