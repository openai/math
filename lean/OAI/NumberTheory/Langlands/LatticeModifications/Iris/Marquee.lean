module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Beam
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dealer
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Booklet
public import OAI.NumberTheory.Langlands.LatticeModifications.Price

/-!
# Beam guarantees over a whole family of challenges

Gate output over one era: a family over apertures, satellite
amplitudes and (sub)masks. Meter uses annual plates for the actual
endpoint, not a coupon. Damage based on the width of the requested
mask (not the cell size in a partition of that mask).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Custodian

variable {I : Type} {M : Machine I} {L : Lamps M}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

def Marquee (r : PIT.Station I) (X Y : Finset ℕ) (H J : Qty)
    (gross : ℚ → ℝ) (d : ℕ) (f : ℝ) (b : Bid)
    (test : ℝ → BeamTest L (Hill.Cell S)) (Ω : Hill.Cell S) : Prop :=
  ∀ a > 0, ∀ y : ℚ, b.k * a ≤ y →
    ∀ δ ∈ Set.Ioc 0 1, ∀ c, c ≤ Ω → Hill.Narrow δ c → 0 < Worth.mass Ω c →
      Beaming r X Y H (y • J) (test a) c gross (f * Worth.mass Ω c * a^d) (b.damage δ)

variable {p : Nat.Primes} {l : S.Scope p} {s : Spire l}

/-- Actual raw endpoint test for aperture `a`. -/
def BeamTest.meter {h : Holders L} {b : Books h.gears} (z : Booklet h b s.Pair)
    (inn : I → UFrame I) (W : ℝ) (Ω : Hill.Cell S) (a : ℝ) :
    BeamTest L (Hill.Cell S) where
  W := W
  τ i t := (h i).alpha ((h i).width / W * t)
  plate c N := (z.pin inn (fun _ => Worth.link s (Ω ⊓ c) a N)).screen

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
