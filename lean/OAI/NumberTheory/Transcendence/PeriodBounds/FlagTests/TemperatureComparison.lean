module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SharedLabels
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdModels
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ScreenPoints

/-!
# Comparing warm to cold

*Arithmetic estimates* B9 upper comparison; likewise *p-adic Schanuel*. No lower bounds here.
The two wheels can use *different embeddings*. All matrices for
comparison are recorded before embedding (i.e., in benchmark
coordinates).

Includes repeated transforms and row permutations, etc.
For domination of calls we give a form that also works for calls
whose limit is +∞. For the consequence on metric, use component
membership in the cold model.

Uses Conjecture.Template comparison method.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice ShiftedLattice OAI.Analysis
open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score Filter Topology
open GHZ (Bin Tile)

def fluid (f : ValuationType) (a : ℝ) : ℝ :=
  match f with
  | .arch => a
  | @ValuationType.frost _ _ => 0

/-- Pointwise upper condition (at finite v we only need
the integral-input case). -/
def Skirt (v : Profile) (R : Subfield ℂ) (σ : ℂ →+* ℂ) (o : Wheel) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (u : X → ℂ)
    (_base : ∀ i, u i ∈ R),
    (o.fire = .arch →
      o.cost L (σ ∘ u) ≤ v.ρ L u * eu (σ ∘ u) ^ o.t) ∧
    (o.fire ≠ .arch → (∀ i, o.v (σ (u i)) ≤ 1) →
      o.cost L (σ ∘ u) ≤ v.ρ L u)

section
variable {X : Type} [Fintype X] [Nonempty X]
variable (v : Profile) (σ : ℂ →+* ℂ) (o : Wheel) (p q : Tile X)
  (a : Bin p.gen.portLayout q.gen.portLayout) (s : ℝ)

/-- Finite-B comparison at every hub height and on volumes. -/
structure ThermalShift : Prop where
  height (h : ℝ) :
    Real.log (o.face (ticker (voyage σ p) (voyage σ q) a o.fire o.t s) h) ≤
      fee v (a.dst.scene (o.side.hub h) X)
        (vec (a.gen p q).mat) (fun i => a.score p q s i.2)
        + fluid o.fire (o.t/2 * Real.log (2 * Fintype.card X))
  switch :
    bid (voyage σ p) (voyage σ q) a s o ≤
      a.ice p q s v o.side + fluid o.fire (o.t/2 * Real.log 2)

end

variable {ι : Type}

/-- Setting for limit comparison. -/
structure ThermalComparison (C : PriceSystem ι) where
  v : Profile
  tight : v.Tight
  R : Subfield ℂ
  σ : ι → (ℂ →+* ℂ)
  lands {x} (i : ι) : x ∈ R → σ i x ∈ C.K
  skirt : ∀ᶠ i in C.U, Skirt v R (σ i) (C.wheel i)
  b : ColdModel C.mood
  τ : (Σ i, b.J i) → (ℂ →+* ℂ)
  melts : b.Melts v R τ
  side : b.side = C.side

namespace ThermalComparison
variable {C : PriceSystem ι} (P : ThermalComparison C)

structure Sail (X : Safe C.mood) where
  data : Track X
  field (i) : InMat P.R (data.tile i).gen.mat
  shines (i) : Shines C.fire (data.tile i)

variable {X : Safe C.mood} {P}
namespace Sail

@[implicit_reducible]
def hot (x : P.Sail X) : Track X where
  tile i := voyage (P.σ i) (x.data.tile i)
  rad := x.data.rad
  sites := x.data.sites
  field i k j := P.lands i (x.field i k j)

def warm (x : P.Sail X) : Ground C X := x.hot.lat C

abbrev cold (x : P.Sail X) := P.b.showAt P.τ x.data

end Sail

/-- Includes identification of raw calls with limits of finite
switch volumes (trim sense: in particular, equality to a finite
real means tends-to that real). For cold we also give identification
with deterministic scored volumes. -/
structure Shadow [Hot] (x y : P.Sail X) : Prop where
  vol_warm : vol x.warm = 0
  vol_cold : vol x.cold = 0
  warm (a : Booth x.data y.data) (s : ℝ) :
    call x.warm y.warm s =
      trim C.ultra (fun i => bid (x.hot.tile i) (y.hot.tile i) (a.bin i) s (C.wheel i))
  cold (a : Booth x.data y.data) (s : ℝ) :
    call x.cold y.cold s =
      trim P.b.U (fun p =>
        bid (voyage (P.τ p) (x.data.tile p.1)) (voyage (P.τ p) (y.data.tile p.1))
          (a.bin p.1) s (P.b.C.wheel p))
  scored (a : Booth x.data y.data) (s : ℝ) :
    call x.cold y.cold s =
      trim P.b.U (fun p => a.ice P.v p.1 (C.side p.1) s)
  dominate (s r : ℝ) :
    call x.cold y.cold s ≤ liftH r → call x.warm y.warm s ≤ liftH r
  persist : x.cold = y.cold → x.warm = y.warm
  frame :
    Same (zeroPt P.b.C _) x.cold → Same (zeroPt C X) x.warm
  contract (h k c d) :
    dist (⟨x.warm,h⟩ : Room C X) ⟨y.warm,k⟩ ≤
      dist (⟨x.cold,c⟩ : Room P.b.C (P.b.row X)) ⟨y.cold,d⟩

end ThermalComparison

/-- Unconditional comparison and applicability rules. -/
structure ThermalComparisonLaws : Prop where
  hot : Hot
  canopy (v : Profile) (hv : v.Tight) {R : Subfield ℂ} (σ) (o) (hc : Skirt v R σ o)
    {X : Type} [Fintype X] [Nonempty X]
    (p q : Tile X)
    (hp : InMat R p.gen.mat) (hq : InMat R q.gen.mat)
    (hx : Shines o.fire p) (hy : Shines o.fire q)
    (a : Bin p.gen.portLayout q.gen.portLayout) (s : ℝ) :
    ThermalShift v σ o p q a s
  shadow [Hot] {ι : Type} {C : PriceSystem ι} (P : ThermalComparison C)
    {X : Safe C.mood} (x y : P.Sail X) :
    ThermalComparison.Shadow x y
  wire (f) (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    Shines f (Tile.wire X r)
  taps (f) (X : Type) [Fintype X] [Nonempty X] {a b : ℝ} (t : Taps a b) :
    Shines f (t.tile X)
  prod {f} {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {p : Tile X} {q : Tile Y} :
    Shines f p → Shines f q → Shines f (p.prod q)
  rows {f} {X Y : Type} [Fintype X] [Fintype Y] {p : Tile X} (hp : Shines f p)
    (e : Y ≃ X) :
    Shines f (p.rows e)
  turn {f} {X : Type} [Fintype X] {p : Tile X}
    (hp : Shines f p) {a : AddCommGroup X} (F : Table a)
    (h) (allow : f.Allows (Fintype.card X)) :
    Shines f (p.push F.wing h)
  paid (o : Wheel) {X : Type} [Fintype X] [Nonempty X] (p : Tile X) :
    o.vol (paid p o.fire o.t) = o.vol p.gen + p.pay
  frozen {ι : Type} {m : ValuedScale ι} {b : ColdModel m} {v R σ} (h : b.Melts v R σ)
    {X : Type} [Fintype X] [Nonempty X] (p : Tile X)
    {f} (hp : InMat R p.gen.mat) (hx : Shines f p) (d : Side) :
    p.gen.coldVolume v d 0 + p.pay = 0

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
