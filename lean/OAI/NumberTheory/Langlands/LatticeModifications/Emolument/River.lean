module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Rates
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bank.Layout

/-!
# Offer tiers by incidence-side policy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open PressureRoots Filter
open scoped Ac

open Supply
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {I : Type}

variable {Z : Finset ℕ} (b : PressureRoots.Bank)

def bank (t : Terrain l y) (w : Sigils) (n : ℕ) : Set (t.venue.Pose Z) :=
  {x | t.Allows w n x ∧ ∀ z : Z, b.sideCount z fun i =>
    ((x.pair z).string i).Anchored ((n:ℝ)+1)⁻¹ n}

lemma home_subset_bank (t : Terrain l y) (w : Sigils) (n : ℕ) :
    home (Z := Z) t w n ⊆ bank b t w n := by
  rintro x ⟨h,v⟩
  refine ⟨h, fun z => ?_⟩
  cases b with
  | facing => exact v z _
  | joint => exact ⟨false, v z _⟩
  | double => exact v z

lemma mem_tier (T : I → Terrain l y) (t : Terrain l y) (z : I → Badge → ℕ)
    (A : Badges) (n : ℕ) (i : I) (P : (Terrain.land T t z).poses A i) :
    ⟨i,P⟩ ∈ b.tier (Terrain.land T t z) A n ↔
      P ∈ bank b (T i) (A.withZoom (z i)) n :=
  and_congr (Terrain.land_allows t A T z i n P) Iff.rfl

variable [GenericKit.{0}] (U : UFrame I) (D : Vox R p C) (T : I → Terrain l y)
  (q : Gears) (w : I → Sigils) (Ω : I → ℝ) (h : ∀ i, (T i).venue.Pose Z → ℝ)

def bankBids :
    Offers (rate U T q w) (fun i => Sb (win (Ω i) (D.parcel S (w i)))) where
  Pose i := (T i).venue.Pose Z
  Region := ℕ
  band n i := bank b (T i) (w i) n
  offer i x := bid D (T i) (w i) (Ω i) x (h i x)

lemma bankBids_double :
    bankBids .double U D T q w Ω h = bids U D T q w Ω h := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
