module

public import OAI.NumberTheory.Langlands.Law.Join

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double

open scoped Ac

open Law

variable {A C : Ac.{0}} [Abel A] [Measured A] [Tensor A]

/-- Endpoint inclusion calculus.

* `inc`: formal inclusions (not required strict under the seed observation).
* `finite f d`: including with given finite valuation gap.
* `mono`, `epi`: strict marks for the seed observation.
-/
structure System (S : ActionA C A) where
  inc : ∀ {X Y : C}, Mor X Y → Prop
  finite : ∀ {X Y : C}, Mor X Y → ℝ → Prop
  mono : ∀ {X Y : C}, Mor X Y → Prop
  epi : ∀ {X Y : C}, Mor X Y → Prop
  seq {X Y Z : C} {f : Mor X Y} {g : Mor Y Z} : inc f → inc g → inc (f ≫ₐ g)
  cancel {X Y Z : C} {f g : Mor X Y} {j : Mor Y Z} :
    inc j → f ≫ₐ j = g ≫ₐ j → f = g
  finite_inc {X Y : C} {f : Mor X Y} {d} : finite f d → inc f
  factor {X Y Z : C} {f : Mor X Y} {g : Mor Y Z} {d} :
    inc g → finite (f ≫ₐ g) d →
    ∃ e e', finite f e ∧ finite g e' ∧ d = e + e'
  scale {X Y : C} {f : Mor X Y} {d} :
    finite f d → ∀ a, 0 < len A a → finite (S.map f (aid a)) (d * len A a)
  /-- Enlarge an inclusion to contain an image; mark the sum epi. -/
  enlarge {X Y Z : C} {i : Mor X Z} (f : Mor Y Z) :
    inc i → ∃ (B : C) (j : Mor B Z) (g : Mor (bip X Y) B),
      inc j ∧ epi g ∧ g ≫ₐ j = bip.desc i f
  /-- Pull back an inclusion and mark the map to both slots mono. -/
  pull {X Y Z : C} {i : Mor X Z} (f : Mor Y Z) :
    inc i → ∃ (B : C) (j : Mor B Y) (g : Mor B X),
      inc j ∧ mono (bip.lift j g) ∧ j ≫ₐ f = g ≫ₐ i ∧
      ∀ {D : C} (a : Mor D Y) (b : Mor D X), a ≫ₐ f = b ≫ₐ i →
        ∃ c, c ≫ₐ j = a

variable {S : ActionA C A}

/-- The seed property to double. -/
structure Seed (σ : System S) (L : TLaw C A) : Prop where
  compatible : Compatible S L
  mass {X Y} {f : Mor X Y} : σ.inc f → L.mass X = L.mass Y
  mono {X Y} {f : Mor X Y} : σ.mono f → L.rk f = L.mass X
  epi {X Y} {f : Mor X Y} : σ.epi f → L.rk f = L.mass Y
  efface (Y : C) : ∃ (X : C) (f : Mor X Y), σ.inc f ∧ L.rk f = 0
  bound {X Y} {f : Mor X Y} {d} : σ.finite f d → L.nullity f ≤ d

/-- Normalize the iterated doubling and pass to the limit to invert
all finite inclusions. -/
class AmplificationAPI : Prop where
  amplify {A C : Ac.{0}} [Abel A] [Measured A] [Tensor A]
    [TensorMeasured A] [AllLengths A]
    (join : JoinPrinciple A) {S : ActionA C A} (σ : System S)
    {L : TLaw C A} (h : Seed σ L) :
    ∃ P, Compatible S P ∧ (∀ X, P.mass X = L.mass X) ∧
      ∀ {X Y} {f : Mor X Y} {d}, σ.finite f d → P.rk f = L.mass X

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double
