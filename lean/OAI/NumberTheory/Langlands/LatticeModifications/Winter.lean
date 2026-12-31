module

public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Economy
public import OAI.NumberTheory.Langlands.LatticeModifications.FrostCode.Frost
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Steam
public import OAI.NumberTheory.Langlands.LatticeModifications.Fired
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Warming
public import OAI.NumberTheory.Langlands.LatticeModifications.DeepFill

/-!
# Economic and steam output contract
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Vacuum Mirror Boiler Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Terrain
variable {I : Type}
structure Express (U : UFrame I) (z : I → Badge → ℕ) (T : I → Terrain l y)
    (q : Fuel) (B : Vacuum.Shelf) (r : I → RateCard) : Prop where
  fast {x y : Badge} : x ∈ B.inventory → y ∈ B.inventory →
    x.slot = y.slot → B.slower x y →
    FasterChip U y.chip (fun i => zoomMicro (z i y)) x.chip (fun i => zoomMicro (z i x))
  speed {x y : Badge} : x ∈ B.inventory → y ∈ B.inventory →
    x.slot = y.slot → B.slower x y →
    Tendsto (fun i => (r i).rate x / (r i).rate y) U.f (𝓝 0)
  exact {A} : A ⊆ B.inventory → A.Nonempty →
    ∀ᶠ i in U.f, (r i).unit A = (T i).bounty q (z i) A

end Terrain

namespace Fleet

open CategoryTheory.Langlands

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K}
  (H : Fleet R p) (fit : l.Quake → Prop) (P : Legend.Patch l)

def Steams (f : Face) (D : Set (Terrain l y)) (a : Manometer)
    (ω : FrostCode S.clock.totalDim) : Prop :=
  ∀ M, a ≤ M →
  ∀ {I : Type} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {U : UFrame I} [U.CI] {V : ∀ i, Vocalist R p (C i)}
    {T : I → Terrain l y} {t : Terrain l y}
    {z : I → Badge → ℕ} {g : I → Gear}
    {B : Vacuum.Shelf} {r : I → RateCard} {m : ∀ i, Dust.Mill (g i).N Badge}
    {k : ∀ i, Spark S (V i).vox (z i) (g i) (m i).b},
  t ∈ D → (∀ j ∈ f.slots, fit (t.venue.quake j)) →
  (∀ i, H.Member (V i)) →
  Spark.Morning k U H f T t B.inventory →
  Spark.Plugged V k U B.inventory →
  Terrain.Express U z T (H.ore S) B r →
  (∀ᶠ i in U.f, Boiler.Fired (g i) B.inventory (m i)) →
  ((∀ j ∈ f.slots, (y j).Ordinary) ∨ (∀ᶠ i in U.f, 1 ≤ (g i).c.W)) →
  Kiln.Steam U B (ω.dial M) r g m
      -- definitionally `t.volume f`
      (fun _ x => S.clock.nominal 0 (fun i : f => t.colors i) (fun i => x i)) ∧
    Fire.Ashes U B S.clock.totalDim r (fun i => (g i).c.counter) (fun i => (m i).b)

structure Winter (ω : FrostCode S.clock.totalDim) : Prop where
  awake [Serre.Available.{0}] : ∃ T, H.Awake fit P T
  warming : H.Warming fit
  lunch : H.Lunch fit
  deep : H.DeepFill fit P
  economy : H.Economy fit P
  employer : H.Employer fit P ω.suit
  steams {y : ℕ → S.QuakeShape} (f : Face) (D : Set (Terrain l y)) :
    Terrain.Weft f D → P.Covers f D → ∃ a, H.Steams fit f D a ω

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
