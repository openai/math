module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor
public import OAI.NumberTheory.Langlands.LatticeModifications.Price

/-!
# Wheel surface laws needed for pressure
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

namespace Floor

variable (Q : Floor r h e)

/-- Same screen, both ends, any requested widths. -/
def Sticks (c : s.Pair → ℝ) : Prop :=
  ∀ x y, Squeeze r x y (Q.screen c) (Q.screen c)

/-- Wheel squeezing laws. The aperture margin is strictly positive.
No bound on widths here. For pricing also the unary pullbacks are needed. -/
structure Stable : Prop where
  toll (d : Bool) {b} : e.P.O.Valid b → Q.Sticks (e.toll d b)
  coupon {j : ℝ} : 0 < j → ∀ b, e.O.Valid b →
    ∀ᶠ nj in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ a,
      Q.Sticks (e.coupon nj.1 a nj.2 b)

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
