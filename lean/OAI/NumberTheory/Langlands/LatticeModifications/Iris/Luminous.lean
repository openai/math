module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Booklet
public import OAI.NumberTheory.Langlands.LatticeModifications.Price

/-!
# Peak pulse family

`Luminous` asks for a pulse at each (constant) aperture.
Cells colored by annual coupons at that aperture.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Peak PIT Custodian Worth

variable {I : Type} {M : Machine I} {L : Lamps M}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {Ω : Worth.Mask S}

variable {h : Holders L} {b : Books h.gears}

/-- Constant aperture coloring. -/
def glow (scope : LongBridge.Scope (Worth.mass Ω) Ω)
    (e : Eagle s Ω) (z : Booklet h b s.Pair) (inn : I → UFrame I)
    (W : ℝ) (a : ℚ) : Chromatic L scope.R :=
  fun t j lo =>
    (z.pin inn (fun _ => e.coupon t.1 (scope.cell j) a (fun _ => if lo then W else 0))).screen

def Luminous {R : Turret} (r : PIT.Station I)
    (X Y : Finset ℕ) (H J : Qty) (color : ℚ → Chromatic L R)
    (C : ℚ) (d : ℕ) (m : ℝ) : Prop :=
  ∀ a : ℚ, 0 < a →
    Flammable r X Y H (color a) ((C*a) • H) ((C*a) • J) (m * (a : ℝ)^d)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
