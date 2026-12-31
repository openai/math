module

public import OAI.NumberTheory.Langlands.LatticeModifications.EaglePath
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Relabel
public import OAI.NumberTheory.Langlands.Imprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fort
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallReservoir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Lease

/-!
# A summit and its accounts

Peak analogue of the unary crown. We fix a single setting and
depth (joint label offset range `Ω`). No transport between ranges
or depths. The summit is independent of the matching unary
crown and can accommodate many pairs of input counters.

The `Sovereign` mechanism, like `Reservoir`, allows further
claims about an approved summit (without accumulating fields
in this data module).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall ClockData

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}

abbrev EaglePath.joint (t : EaglePath s) (hΩ : Ω.Nonempty) :=
  t.D.A.retitle (l.imprint hΩ)

/-- The diagram in a setting, avoiding instance inference. -/
abbrev Wall.Setting.etch {R : Roster} (D : Setting R) := D.plaques.diagram

/-- A joint label for this pair. -/
structure Spire.Marks (s : Spire l) (d : l.Imprint Ω) (x : s.Pair) : Prop where
  left : d.left () = x.1.label
  right : d.right () = x.2.label

structure Summit (t : EaglePath s) (Ω : Set (Offset S.n K)) where
  hΩ : Ω.Nonempty
  F : (t.joint hΩ).Fort t.fan
  solid : F.Solid
  ν₀ : (l.imprint hΩ).Trace
  L : (l.imprint hΩ).Trace → F.bunker.Ledger
  view : Bool → (l.imprint hΩ).View (l.setting Unit)
  leg (b x) : (view b).project ((l.imprint hΩ).etch x) =
    (l.setting Unit).etch (Plaque.Geo.Track.leg b x)
  site : ℕ → s.Pair → F.bunker.Site

namespace Summit

variable (σ : Summit t Ω)

abbrev A := t.joint σ.hΩ

abbrev X := σ.F.X
abbrev crop (ν) := (σ.L ν).crop

def estate : σ.F.bunker.Estate S.clock.PeakPigment :=
  ⟨t.rent.Wide,True,fun i => t.air.grade (σ.X i)⟩

abbrev orchard (ν) := σ.estate.orchard (σ.L ν)

abbrev O := σ.orchard σ.ν₀

abbrev sale (ν : σ.A.D.Trace) : σ.O.Sale :=
  ⟨(σ.orchard ν).gross,(σ.orchard ν).pay,(σ.orchard ν).leak⟩

lemma reprice_sale (ν) : (σ.sale ν).reprice = σ.orchard ν := rfl

/-- Approved summit basics. No seller-specific claims here. -/
structure Sound : Prop where
  valid : t.Valid
  dim (i) : 0 < S.clock.dim i
  average : σ.A.D.Average σ.ν₀
  policy : σ.estate.Sound
  paid {ν} : σ.A.D.Balanced ν → (σ.L ν).Paid
  gross {ν} : σ.A.D.Average ν → ∀ x, (σ.orchard ν).gross x = PeakWidth.raw s.w x
  height (i) : t.air.Height (σ.X i) t.rent

end Summit

structure Sovereign where
  min : Threshold
  accept {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
    {t : EaglePath s} {Ω : Set (Offset S.n K)} (σ : Summit t Ω) : Prop

namespace Sovereign

def Every (k : Sovereign)
    (P : ∀ {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
      {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
      {t : EaglePath s} {Ω : Set (Offset S.n K)}, Summit t Ω → Prop) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
    {t : EaglePath s} {Ω : Set (Offset S.n K)} {σ : Summit t Ω}, k.accept σ → P σ

structure Reigns (k : Sovereign) : Prop where
  issue {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
    (t : EaglePath s) {Ω : Set (Offset S.n K)}
    (hΩ : Ω.Nonempty) {ν} : (l.imprint hΩ).Average ν →
      t.Valid → k.min t.air.shape ≤ t.D.floor → (∀ i, 0 < S.clock.dim i) →
      ∃ σ : Summit t Ω, k.accept σ
  sound : k.Every fun σ => σ.Sound
  high : k.Every fun {_ _ _ _ _ _ _ t _} _ => k.min t.air.shape ≤ t.D.floor

end Sovereign

end OAI.NumberTheory.Langlands.LatticeModifications
