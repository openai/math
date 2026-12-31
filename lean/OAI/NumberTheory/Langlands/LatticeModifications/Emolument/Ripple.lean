module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.River
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook

/-!
# Surface criterion to enlarge offer tiers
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

variable [GenericKit.{0}] {U : UFrame I}

/-- Any home-envelope stays an envelope under enlargement to any choice of
incidence-side policy per slot (or their joint version). For any window at
least as high as the fees. -/
def Ripple (U : UFrame I) (D : Vox R p C) (T : I → Terrain l y)
    (q : Gears) (w : I → Sigils) {Z : Finset ℕ} (h : ∀ i, (T i).venue.Pose Z → ℝ) : Prop :=
  ∀ {Ω : I → ℝ} {L : ℝ}, (∀ᶠ i in U.f, L ≤ Ω i ∧ ∀ P, h i P ≤ L) →
  ∀ {B}, (bids U D T q w Ω h).Envelope B →
    ∀ b, (bankBids b U D T q w Ω h).Envelope B

variable [Serre.Available.{0}]

def Current (U : UFrame I) (r : Station I l y) (D : Vox R p C) (q : Gears)
    (A : Badges) (h : ∀ i, r.poses A i → ℝ) : Prop :=
  let c := r.capsule (fun _ => D) q ⊤ A
  ∀ b : PressureRoots.Bank,
    ∃ (hc : c.Valid U) (g : U.Sky (r.poses A) → ℝ),
    (∀ x ∈ b.domain r A U, Tendsto (fun y => h y.1 y.2) x.f (nhds (g x))) ∧
    ∀ v : Viewport U, (∀ i, v.width i = 1) →
      let P := (c.book hc v).book.surface
      ∀ a, P.Covers a (r.Home U A) g → P.Covers a (b.domain r A U) g

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
