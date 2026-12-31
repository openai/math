module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Shines
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Kiln

/-!
# Proposed burner service at a peak station

Aperture `a`, paid mask `c`. Salesmanship units:
* width rays H and J have equal pigment u;
* the station charges `gateGross` in the satellite slot;
* `t` is the rate per physical unit of the satellite (the caller
  supplies the gross-times-rate identity).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen

open Mandate PIT Sponge Cuisine Quest Iris

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type} {M : Machine I}
    {P : Site l y} [Serre.Available.{0}]

/-- At one station, aperture and whole-mask layout, with a fixed dealer. -/
def KilnBeacon (d : Dealer S) (r : Cab M P) (C : CurtainFor r)
    (a : ℚ) (Ω : Worth.Mask S) : Prop :=
  ∀ {b H J u}, CallSign P d b H J u →
  ∀ {c}, c ≤ Ω → 0 < Worth.mass Ω c →
  ∀ δ ∈ Set.Ioc 0 1, Hill.Narrow δ c →
  ∀ x h : ℚ, 0 < x → b.k * a ≤ h → Snow P a (x • H + h • J) →
  ∀ t, t * gateGross S u h = S.clock.kappa 0 P.s.w * Worth.mass Ω c * (a:ℝ)^S.clock.totalDim →
    Coalfire (station r) (recipe r C a) c {P.s.x} {P.s.y} (x • H) (h • J) t (b.damage δ)

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
