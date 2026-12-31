module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Trader

/-!
# Displayed movement along wheel prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open Pillar (Button Annual)
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

namespace Floor
variable (Q : Floor r h e) (d : Bool)

variable {Y : I → Tokens}

/-- Step action of a worker. -/
def action (x : Button M Y) : StepOp Y (fun i => (x i).carrier) := fun i => (x i).val

/-- Pays from screen `c` to screen `c'`, and detects by pullback,
on all marked applications which end marked. -/
def Stages (x : Button M Y) (c c' : s.Pair → ℝ) : Prop :=
  ∀ ⦃u v A B m⦄, OrdMark r u A m → OrdMark r v B m → Annual.Later r A Y B m →
    Ble r L m (fun i => (action x).push (Q.screen c) i (A i) (B i))
      (fun i => (Q.screen c').wr i (B i) (x i).carrier) ∧
    Ble r L m (fun i => (action x).pull (Q.screen c') i (A i) (B i))
      (fun i => (Q.screen c).wr i (A i) (x i).carrier)

/-- Wheel movement extension. Apertures only away from zero; thresholds
depend on fees and unary pigment, not masks or workers. -/
structure Paved : Prop where
  toll (d : Bool) {Y} {x : Button M Y} {δ b a} :
    Q.Agent d x δ b → e.P.O.Valid a → Q.Stages x (e.toll d a) (e.toll d (a+b))
  pair (d : Bool) {Y} {x : Button M Y} {δ b a z} :
    Q.Agent d x δ b → e.P.O.Valid a → e.P.O.Valid z →
    Q.Stages x (e.toll d a + e.toll (!d) z) (e.toll d (a+b) + e.toll (!d) z)
  coupon (d : Bool) (δ : S.clock.Pigment → ℝ) {b j z} :
    e.P.O.Valid b → 0 < j → e.O.Valid z → e.O.Valid (z + e.via d b) →
    ∀ᶠ nj in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ a Y (x : Button M Y),
      Q.Agent d x δ b →
      Q.Stages x (e.coupon nj.1 a nj.2 z) (e.coupon nj.1 a nj.2 (z + e.via d b))

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
