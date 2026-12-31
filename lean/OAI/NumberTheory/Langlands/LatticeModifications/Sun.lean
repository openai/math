module

public import OAI.NumberTheory.Langlands.LatticeModifications.Winter
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Furnace
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainVolume

/-! Variant winter input to support a rewalk with fresh dials -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Supply Vacuum Mirror Boiler Filter

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K}

set_option backward.isDefEq.respectTransparency.types false in
def Fleet.Sunny (H : Fleet R p) (fit : l.Quake → Prop) (f : Face) (D : Set (Terrain l y))
    (τ : Crystal.Tuning) (a : Manometer) : Prop :=
  ∀ {I : Type} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    [∀ i, Subsingleton (Eval (C i))]
    {U : UFrame I} [U.CI] {V : ∀ i, Vocalist R p (C i)}
    {T : I → Terrain l y} {t : Terrain l y}
    {z : I → Badge → ℕ} {g : I → Gear}
    {B : Vacuum.Shelf} {r : I → RateCard} {m : ∀ i, Dust.Mill (g i).N Badge}
    {k : ∀ i, Spark S (V i).vox (z i) (g i) (m i).b},
  ∀ (_ : t ∈ D) (fits : ∀ j ∈ f.slots, fit (t.venue.quake j))
    (member : ∀ i, H.Member (V i))
    (morning : Spark.Morning k U H f T t B.inventory),
  Spark.Plugged V k U B.inventory →
  Terrain.Express U z T (H.ore S) B r →
  (∀ᶠ i in U.f, Boiler.Fired (g i) B.inventory (m i)) →
  ((∀ j ∈ f.slots, (y j).Ordinary) ∨ (∀ᶠ i in U.f, 1 ≤ (g i).c.W)) →
  Furnace a τ.list S.clock.totalDim B (t.volume f) r
    (Ride.start fit morning.climate fits morning.valid member g).box m

class SunKit : Prop where
  fires {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
    {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {K : LabelKit} {R : RateAtlas K}
    {H : Fleet R p} {fit : l.Quake → Prop} {P : Legend.Patch l}
    {τ} (awake : H.Awake fit P τ) (wd : 0 < S.clock.totalDim)
    {f} {D : Set (Terrain l y)}
    (weft : Terrain.Weft f D) (cover : P.Covers f D) :
    ∃ a, H.Sunny fit f D τ a

end OAI.NumberTheory.Langlands.LatticeModifications
