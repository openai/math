module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Inbox
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Yield
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.Star
public import OAI.CategoryTheory.Langlands.WindowTensor

/-!
# Actual Era ordinary reimbursement

Companion to Winter contract. Here unmoored upper end requires the escape regime.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Supply

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}

def Fleet.Revenue (H : Fleet R p) (fit : l.Quake → Prop) : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {I : Type} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {U : UFrame I} {D : ∀ i, Vox R p (C i)}
    {f : Face} {T : I → Terrain l y} {t : Terrain l y} {z : I → Badge → ℕ} {A},
  Terrain.Climate U f T t →
  (∀ j ∈ f.slots, fit (t.venue.quake j)) →
  Terrain.On U f A z →
  (∀ i, H.has (D i)) →
  A.Nonempty →
  let r := Terrain.land T t z
  let c := r.capsule D (H.gears S.chassis) ⊤ A
  c.Valid U ∧ c.Efficient U ∧ c.Paid U (r.Allows A) (t.sched.harvest A)

end OAI.NumberTheory.Langlands.LatticeModifications
