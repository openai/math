module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Jeweler
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Arc

/-! # Exchange coverage by centered interpolation -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Mandate Wall Peak PIT Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Rees

def Kiln : Prop :=
  ∀ ⦃F : Type⦄ [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
    {I : Type} {M : Machine I} [Serre.Available.{0}]
    {r : Cab M P} {c : Census} {j : Jubilee P} {a : Staff M},
    j.Wages r c a →
    ∀ {h : ℚ} (n : Window h) (w : Bracket (j.port r a) (j.starboard r a))
      (x : (j.H.counter false j.X).Yaw) (y : (j.H.counter true j.Y).Yaw)
      (d : Bool) (b : Worth.Mask S) {Z},
    w.left.yaw = 0 → w.right.yaw = 0 →
    Bracket.Open (j.duo r a) h (strike w x y false) →
    Bracket.Open (j.duo r a) h (strike w x y true) →
    Arc P.s (n : ℚ) (tune j.H false j.X x) (tune j.H true j.Y y) d
      (↑(j.Ω ⊓ b) : Set _) Z →
    Crossbar (j.bourse r a) w n x y d b

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
