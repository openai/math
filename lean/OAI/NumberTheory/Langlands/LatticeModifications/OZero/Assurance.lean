module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Reader
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Earnings

/-!
# Mask earnings assurance at a valid epoch

We use `Envelope` to express the actual lattice of earnings.
Certification means the Envelope criterion as used in the
apparatus is valid (satisfiable, and precisely the actual
earnings). At the usage epochs we want this certification for all
paid price masks employed; see `../ZPay/Ages`.

It is important to discharge feasibility too (existence of an
Envelope, positive wage width, available Station and durations).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Filter Supply PressureRoots Emolument

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable (U : UFrame I) (D : Vox R p C) (T : I → Terrain l y)
  (q : Gears) (A : Badges) (z : I → Badge → ℕ) (Ω : I → ℝ)

/-- A workspace actually in a valid (terrain) regime. -/
def ValidDesk : Prop :=
  (∀ᶠ i in U.f, 0 < Ω i) ∧
  ∃ t, (Terrain.land T t z).Valid U A

/-- Fee bound `H`, also charging within wage width. -/
def Capped (h : ∀ i, (T i).venue.Pose A.slots → ℝ) : Prop :=
  ∃ H > 0, ∀ᶠ i in U.f, ∀ x, h i x ≤ Ω i ∧ h i x ≤ H

/-- Price criterion: one Envelope at these prices verified,
with all bank options. -/
def Credited (h : ∀ i, (T i).venue.Pose A.slots → ℝ) : Prop :=
  Capped U T A Ω h ∧
  Reframable U T A h ∧
  ∃ B, ∀ b, (bankBids b U D T q (fun i => A.withZoom (z i)) Ω h).Envelope B

/-- The Envelope test used to express earnings at the desk year. -/
abbrev Earns (h : ∀ i, (T i).venue.Pose A.slots → ℝ)
    (B : ∀ i, Sb (win (Ω i) (D.parcel S (A.withZoom (z i))))) : Prop :=
  (bids U D T q (fun i => A.withZoom (z i)) Ω h).Envelope B

variable {D}

/-- Certified wage prices. -/
def Certified (σ : Sampler D l y) (h : ∀ i, (T i).venue.Pose A.slots → ℝ) : Prop :=
  (∃ B, Earns U D T q A z Ω h B) ∧
  (∃ d, Reach U T A z Ω h d) ∧
  ∀ t, (Terrain.land T t z).Valid U A →
    ∀ d, Reach U T A z Ω h d →
      ∀ b tight B, Earns U D T q A z Ω h B ↔
        (earnings σ b U T t q A z Ω h d tight).Envelope B

variable {U T q A z Ω} {h : ∀ i, (T i).venue.Pose A.slots → ℝ}

lemma interval {B} (hB : ∀ b, (bankBids b U D T q (fun i => A.withZoom (z i)) Ω h).Envelope B) (b : Bank)
    (X : ∀ i, Sb (win (Ω i) (D.parcel S (A.withZoom (z i))))) :
    Earns U D T q A z Ω h X ↔ (bankBids b U D T q (fun i => A.withZoom (z i)) Ω h).Envelope X := by
  constructor
  · intro x
    exact (hB b).congr ((hB .double).least x.covers) (x.least (hB .double).covers)
  · intro x
    exact (hB .double).congr ((hB b).least x.covers) (x.least (hB b).covers)

theorem Credited.certified {σ : Sampler D l y} (read : Reader σ)
    (desk : ValidDesk U T A z Ω) (cred : Credited U D T q A z Ω h) :
    Certified U T q A z Ω σ h := by
  obtain ⟨⟨H,hH,bd⟩,inv,B,hB⟩ := cred
  refine ⟨⟨B,hB .double⟩,?_,?_⟩
  · refine ⟨fun i b => ((A.withZoom (z i)).micro b).peak * H,H,hH,?_⟩
    filter_upwards [desk.1,bd] with i width cap
    exact ⟨width,cap,fun _ _ => le_rfl⟩
  intro t hr d reach b tight X
  rw [interval hB b]
  exact (earnings_iff read.valid reach hr (read.anchors hr b) inv (read.stable hr)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
