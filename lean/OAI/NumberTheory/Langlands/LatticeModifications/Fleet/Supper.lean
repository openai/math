module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Inbox
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.Dab
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.Star

/-!
# Ordinary reimbursement, full station width
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}

def Fleet.Supper (H : Fleet R p) (fit : l.Quake → Prop) : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {I : Type} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {U : UFrame I} [U.CI]
    {D : ∀ i, Vox R p (C i)} {r : Station I l y} {A},
  r.Valid U A →
  (∀ j ∈ A.slots, fit (r.v0.quake j)) →
  (∀ i, H.has (D i)) →
  let c := r.capsule D (H.gears S.chassis) ⊤ A
  c.Valid U ∧ c.Efficient U ∧
    (A.slots.card = 1 → c.Paid U (r.Allows A) (r.s0.wage r.x ⊤ A))

end OAI.NumberTheory.Langlands.LatticeModifications
