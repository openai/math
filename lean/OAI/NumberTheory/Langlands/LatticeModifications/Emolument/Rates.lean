module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Arrays
public import OAI.NumberTheory.Langlands.LatticeModifications.Market

/-!
# Prices on poses; home offers

Compare P4 `force:env`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory.Langlands

open Filter

open Supply
open scoped Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {I : Type}

variable {Z : Finset ℕ}

/-- One offer through a window Ω at price (height) r. -/
def bid (D : Vox R p C) (t : Terrain l y) (w : Sigils)
    (Ω : ℝ) (x : t.venue.Pose Z) (r : ℝ) :
    Sb (win Ω (D.parcel S w)) :=
  genRed Ω (D.rect t w x) ⊓ Depths.K r _

/-- Home pose tiers: admissible and anchored on both sides. -/
def home (t : Terrain l y) (w : Sigils) (n : ℕ) : Set (t.venue.Pose Z) :=
  {x | t.Allows w n x ∧ x.Moored n}

variable (U : UFrame I) (D : Vox R p C) (T : I → Terrain l y)
  (q : Gears) (w : I → Sigils)

/-- d_A unit and p_A mass. -/
def rate : Micro U where
  unit i := (T i).unit q (w i)
  mass i := (w i).mass
  unit_pos _ := Terrain.unit_pos ..
  mass_pos _ := Sigils.mass_pos _

/-- Pose offers on Home. -/
def bids (Ω : I → ℝ) (h : ∀ i, (T i).venue.Pose Z → ℝ) :
    Offers (rate U T q w) (fun i => Sb (win (Ω i) (D.parcel S (w i)))) where
  Pose i := (T i).venue.Pose Z
  Region := ℕ
  band n i := home (T i) (w i) n
  offer i x := bid D (T i) (w i) (Ω i) x (h i x)

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
