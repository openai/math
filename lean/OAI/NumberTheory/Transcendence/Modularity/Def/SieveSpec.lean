module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveInterpolate
public import OAI.NumberTheory.Transcendence.Modularity.Def.SelmerSelect
public import OAI.NumberTheory.Transcendence.Arith.Place.Relative
public import OAI.NumberTheory.Transcendence.Arith.Relative


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Arith Local Filter NumberField

variable {p : Nat.Primes}

structure SieveProperty (ρ : Res p) (E : IntermediateField ℚ ℂ) [NumberField E] : Prop where
  detect (u : Eˣ) :
    ∀ᶠ Q in Enforce ρ,
      (∀ q ∈ Q, ∀ v : PPlace E (q : Nat.Primes), ∃ y, y^p.val = v.place.algebraUnits u) →
        ∃ y ζ : Eˣ, IsOfFinOrder ζ ∧ ∃ i : ℕ, (i = 0 ∨ p.val = 2) ∧
          u.val = (ζ * y^p.val).val * (2 : E)^i
  noFourth (hp : p.val = 2) (u : Eˣ) :
    ∀ᶠ Q in Enforce ρ,
      ¬ ∀ q ∈ Q, ∀ v : PPlace E (q : Nat.Primes),
        ∃ y : v.place.Completionˣ, (y.val)^4 = (v.place.algebraUnits u).val^2 * 2
  imaginary (hp : p.val = 2) : IsTotallyComplex E
  nonsquare (hp : p.val = 2) :
    ¬ IsSquare (-1 : E) ∧ ¬ IsSquare (2 : E) ∧ ¬ IsSquare (-2 : E)

def Sieve : Prop :=
  ∀ (p : Nat.Primes) (ρ : Res p), ρ.Good →
    (∃ g, Test ρ g ∧ cycQ p g = 1) ∧
    ∀ H : Subgroup (projG ρ), Admissible p H →
      ∀ E : IntermediateField ℚ ℂ, [NumberField E] →
        GK E = H.comap (proj ρ).rangeRestrict →
        SieveProperty ρ E

end OAI.NumberTheory.Transcendence.Modularity.Def
