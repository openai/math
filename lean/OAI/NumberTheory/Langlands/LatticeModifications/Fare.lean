module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat.Played
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Horn
public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Deck

/-!
# Policy for finite point joins
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Supply KH Solo Filter
open scoped _root_.Topology

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}]


/-- Activation and tariff for the eligible points. -/
structure FifeTune (W : Palace S) (D : Daylight S) : Prop where
  play {I : Type} {U : UFrame I} {d : Deck U} {P : Pulp W} {g j a o m x b} :
    P.Viable → P.Horn D g j a o → P.RankDeck g d m →
    XP.Live g a x b → 0 < b → P.seat.Played g d m x b o
  tariff {I : Type} {U : UFrame I} {d : Deck U} {P : Pulp W} {g j m x A n} :
    P.Viable → P.RankDeck g d m → g.slots = {j} → Tier d g 3 x A n →
    ∀ᶠ i in U.f, P.seat.rate g d m A n i = P.vol * P.t.unit W.bg.gears (glyph d A i)

/-- Switching for the raw seat rank of finite joins. Each point can
individually pick its viable appointment turn to qualify. -/
def Carousel (W : Palace S) (D : Daylight S) : Prop :=
  ∀ {P : Pulp W} {f : Face} {j : ℕ} {a : ℚ} {M : Type} (cat : M → P.seat.Opals) {c : ℚ},
    P.Viable → f ⊆ P.face → f.slots = {j} → c ∈ Set.Ioo 0 a →
    (∀ m, ∃ turn, let p := {P with turn}; p.Viable ∧ p.Horn D f j a (cat m)) →
    ∀ s : Finset M, Anther.Fair f c
      (fun b w => rk (s.sup fun m => cat m b w) / P.t.unit W.bg.gears w)

end OAI.NumberTheory.Langlands.LatticeModifications
