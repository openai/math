module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Griddle

/-!
# Acting for wages

API: general sampler-to-wage activator (also for credit). Not
assuming a single fixed legend covers a patch: this is a local test
at any Ride and a *single* requested height of activation, with a
possibly nonconstant mask on sites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Mirror Custodian Crystal

universe u

namespace Ride

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}
  {H : Fleet R p} {fit : l.Quake → Prop} [Serre.Available.{0}]
  (d : Ride H fit)

abbrev Seat (Z : Finset ℕ) (M : Type u) :=
  {Z' : Finset ℕ} → Z' = Z → ∀ i, (d.T i).venue.Pose Z' → M

/-- Recorded with matching account (wallet) and pressure prices (photos). -/
structure Recording {g : d.I → Gear} {b : Books g} (k : d.Train g b)
    {Z : Finset ℕ} {M : Type u} (site : d.Seat Z M)
    (W : Wallet d.U g M b) (pic : d.box.Still M) : Prop where
  rise : Rise k
  plugged : Spark.Plugged d.q k d.U d.mask
  payer (A) (ha : d.ok Z A) : W A = d.journal (site ha.slots) k
  photo (A) (ha : d.ok Z A) f (v : d.box.valid A) :
    pic A f = d.poster (site ha.slots) v f

/-- The activation principle. -/
def Act (D : ℕ → ℝ → ℝ) : Prop :=
  ∀ {g : d.I → Gear} {b : Books g} {k : d.Train g b} {Z} {M : Type u}
    {site : d.Seat Z M} {W pic} {L : Shelves g} {q : Cue M} {act : M → ℝ} {h : ℝ},
    d.Recording k site W pic →
    (∀ᶠ i in d.U.f, Stock (L i)) →
    q.Sound (d.ok Z) →
    (∀ x, act x ∈ Set.Icc 0 1) →
    0 < h →
    (∀ (tent : BoxTent S) (cap : ℕ → ℝ), (∀ i, 0 < cap i) →
      ∃ K : Set (S.Pegboard Z → ℝ), GoodCone K ∧ 1 ∈ wing K ∧
        d.box.Scores (tent.strip d.r d.U cap K) act pic q (· = h)) →
    let n := Fintype.card (S.Pegboard Z)
    0 < n →
    ∀ {A B C a c m N}, CatWords A B C → Terrain.Behind d.U d.z B A →
      q.plays A a m → q.plays B c 1 → q.plays C (a+c) N → 1 ≤ m →
      (W A).crate.Room (a+h • act) →
      (W B).crate.Room (c+h • act) →
      (W C).crate.Room (a+c+h • act) →
      (W A).Griddle (W B) (W C) L (b.mul A B C) n (D n)
        a (a+h • act) c (c+h • act) (a+c+h • act) h m (q.budget / n.factorial)

end Ride

class ActKit : Prop where
  issue [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}] (T : Tuning) :
    ∃ D : ℕ → ℝ → ℝ, (∀ n, Dimmer (D n)) ∧
      ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
        {p : Nat.Primes} {l : S.Scope p} {fit : l.Quake → Prop}
        {K : LabelKit} {R : RateAtlas K} {H : Fleet R p},
        Fleet.BoxLaw.{0} H T → ∀ d : Ride H fit, Ride.Act.{u} d D

end OAI.NumberTheory.Langlands.LatticeModifications
