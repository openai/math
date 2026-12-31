module

public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceMorning
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.Purse
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor

/-!
# Retier value interface

The same ambient crate, with tiers narrowed to poses anchored to
depth d. For d≥1 this is smaller even than the narrowest possible
mooring constraint. Equality of values here will allow horizontal pay
transfer when chamber poses need not come from wall poses *at the same
mooring depth*.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Mirror Epic Supply

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}

def Spark.deeper {y : ℕ → S.QuakeShape} {I : Type} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    {D : ∀ i, Vox R p (C i)} {z : I → Badge → ℕ} {g : I → Gear}
    {b : ∀ i, Book (g i).N Badge}
    (k : ∀ i, Spark S (D i) (z i) (g i) (b i))
    (U : UFrame I) (T : I → Terrain l y) (q : Fuel) (A : Badges)
    {M : Type*} (site : ∀ i, (T i).poses A → M) (d : ℝ) :
    Crate U g M (fun i => (k i).amb.v A) :=
  ⟨fun i => { (k i).stall (T i) q A (site i) with
    tier := fun n => {v : (T i).poses A | (T i).Allows (A.withZoom (z i)) n v ∧ v.Anchored d n} }⟩

def Fleet.DeepFill (H : Fleet R p) (fit : l.Quake → Prop) (P : Legend.Patch l) : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {I : Type} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {U : UFrame I} [U.CI] {D : ∀ i, Vox R p (C i)}
    {f : Face} {T : I → Terrain l y} {t : Terrain l y}
    {z : I → Badge → ℕ} {g : I → Gear}
    {b : ∀ i, Book (g i).N Badge} {mask}
    {k : ∀ i, Spark S (D i) (z i) (g i) (b i)},
  (∀ j ∈ f.slots, fit (t.venue.quake j)) →
  Spark.Morning k U H f T t mask →
  ∀ {j}, (y j).Ordinary →
  ∀ {σ} (L : Legend l y {j} σ), P.OpenAt L t.venue →
  ∀ {A : Badges}, A ⊆ mask → A.slots = {j} →
    let q := (Spark.wallet k U T (H.ore S) L A).crate
    q.Healthy → ∀ a, q.Room a → L.O.Valid a →
      ∀ d : ℝ, 1 ≤ d →
        let q' := Spark.deeper k U T (H.ore S) A (fun _ => L.loc) d
        q'.Healthy → q'.value a = q.value a

end OAI.NumberTheory.Langlands.LatticeModifications
