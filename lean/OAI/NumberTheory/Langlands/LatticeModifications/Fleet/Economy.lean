module

public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceHarp
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceMorning
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.ProvinceResults

/-!
# Era output contracts

Economic output at a fixed geography (scope and fitness predicate,
patch of legends) and fleet. The uniform steam output will additionally
have a bounded terrain palette as input.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Mirror Epic Supply

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  (H : Fleet R p) (fit : l.Quake → Prop) (P : Legend.Patch l)

namespace Fleet

open CategoryTheory.Langlands

section
variable {I : Type} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  (U : UFrame I) (D : ∀ i, Vox R p (C i))
  (T : I → Terrain l y) (t : Terrain l y) (z : I → Badge → ℕ)
  (A : Badges) (g : I → Gear)

local notation "r" => Terrain.land T t z
local notation "cap" => Station.capsule r D (Fuel.gears (ore H S)) ⊤ A

structure Business : Prop where
  valid : (cap).Valid U
  rich {B} (m : Shipment g B cap) {M : Type} (site : ∀ i, (T i).poses A → M) :
    let q := m.crate ((r).store A site) U
    q.Healthy → ∀ c, q.Deep c → q.value (fun _ => c) = c * t.sched.harvest A
  fiscal {B} (m : Shipment g B cap)
    {Z σ} (L : Legend l y Z σ) :
    A.slots = Z →
    P.OpenAt L t.venue →
    let q := m.crate ((r).store A (fun _ => L.loc)) U
    q.Healthy → q.Fiscal L.O (L.width t A)

end

def Economy : Prop :=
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
  ∀ g, H.Business P U D T t z A g

def Employer (d : Finset ℕ → ℝ → ℝ) : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {I : Type} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {U : UFrame I} [U.CI] {V : ∀ i, Vocalist R p (C i)}
    {f : Face} {T : I → Terrain l y} {t : Terrain l y}
    {z : I → Badge → ℕ} {g : I → Gear}
    {b : ∀ i, Book (g i).N Badge} {mask}
    {k : ∀ i, Spark S (V i).vox (z i) (g i) (b i)},
  (∀ j ∈ f.slots, fit (t.venue.quake j)) →
  (∀ i, H.Member (V i)) →
  Spark.Morning k U H f T t mask →
  Spark.Results k U T t (H.ore S) mask P (Spark.Plugged V k U mask) d

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
