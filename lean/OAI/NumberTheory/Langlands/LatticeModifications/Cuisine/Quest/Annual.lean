module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Canon
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Plot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Shines
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Corona
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year.Roadtrip

/-!
# Binary anchor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply Mandate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

variable [Serre.Available.{0}] {M : Machine I} {P : Site l y}

/-- Positive width-anchoring for the intrinsic contact.
See `AnnualAnchor.ground` for conditions, including plot access
at all good rational-velocity drives. -/
def Anchor (r : Cab M P) :=
  ∀ {c : CurtainFor r} {g : ℝ} {j : ℚ} {wide : Qty → Prop},
    Shines r c j → P.Clear g → 0 < j →
    (∀ z, wide z → P.F.White z → BoothWide P g j z) →
    ∀ d, BareMint (station r) (r.station (P.side d)) r.bare
      (recipe r c j) wide (S.clock.totalDim+1)

open Lander Author
open scoped Ac

class AnnualAnchor : Prop where
  ground
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    {U : UFrame I} {K : Ac.{0}} [Tensor K] {E : Costumer K}
    {σ : Script} {T : Lander.Plate l E σ}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Lander.Tape T D} {b : Album x U} {P : Site l y}
    {a : Year b P} {H : Head P} {c : Census} {g : Sovereign} :
    P.Good → H.Enough c g.min →
    (∀ w, (P.drive w).Good → (P.drive w).s.Rational →
      (a.drive w).Active c g ∧
      (∃ t, Rich (a.drive w).cab t) ∧
      ∀ Ω, 0 < Worth.mass Ω Ω → ∃ T σ, (Plot.mk (H.drive w) T Ω σ).Approved c g) →
    Anchor a.cab

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
