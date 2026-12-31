module
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace
public import OAI.NumberTheory.Langlands.CliffAltitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Province
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Band

/-!
# Geometry and economics overheads for a link

Low interface for wages.

* `Airspace`: depth gauge. `PeakRent`: horizontal payment & stock reserve.
* `Eagle`: data for the link. One province (same ordinary slot in both
positions); one peak orchard (`O`). We may use different accounts (pay,
leak certificates, gross formula) for different slices of the overall
mask; this is lower-level common data.
* `Eagle.Valid`: overall link validity. Includes `Usable` for these
accounts (to be required also for subsidiary accounts).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard

variable {σ : Type}

/-- Variable accounts on a fixed orchard. -/
structure Sale (O : Orchard σ) where
  gross : (σ → ℝ) → ℝ
  pay : (σ → ℝ) → O.Fee → ℝ
  leak : (σ → ℝ) → O.Fee → O.Fee → ℝ → Prop

abbrev Sale.reprice {O : Orchard σ} (u : O.Sale) : Orchard σ :=
  { O with gross := u.gross, pay := u.pay, leak := u.leak }

abbrev current (O : Orchard σ) : O.Sale := ⟨O.gross,O.pay,O.leak⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup FieldSetup.Scope Wall Pillar Filter
open ClockData ClockData.PeakWidth

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}

def Spire.band (s : Spire l) (z : S.clock.Jump → ℝ) : Prop :=
  InBand p (S.clock.span z ∘ (s.q.arr false).panelEquiv)

structure PeakRent (_s : Spire l) where
  v : S.clock.Jump → ℝ
  k : ℝ

variable {s : Spire l}

structure PeakRent.Wide (r : PeakRent s) (z : S.clock.PeakWidth) : Prop where
  pos : 0 < ap z
  x : ap z < r.k * mx z
  y : ap z < r.k * my z
  band : s.band (total z - ap z • r.v)

structure Eagle (s : Spire l) (Ω : Set (Offset S.n F)) extends Airspace s where
  rent : PeakRent s
  P : Province l
  O : Orchard S.clock.PeakPigment
  site : ℕ → s.Pair → O.S
  portal : Bool → O.S → P.O.S

namespace Eagle

variable {Ω : Set (Offset S.n F)} (e : Eagle s Ω)

/-- Road to move a unary cube step across, with arbitrary nonnegative
linear charges `f` and `g` to stock. -/
def road (u : e.O.Sale) (b : Bool) (f g : (S.clock.Pigment → ℝ) →ₗ[ℝ] ℝ) :
    e.P.O.Road u.reprice :=
  ⟨assemble S.clock.bleed 0 f g, e.portal b⟩


structure Usable (u : e.O.Sale) : Prop where
  sound : u.reprice.Sound
  tucked : u.reprice.Tucked
  free : u.reprice.Free
  mix : u.reprice.native.Mixable
  road (b : Bool) (f g : (S.clock.Pigment → ℝ) →ₗ[ℝ] ℝ) :
    (∀ x, e.P.O.wide x → 0 ≤ f x ∧ 0 ≤ g x) →
    (e.road u b f g).Mixable
  gross (x) : u.gross x = raw s.w x

structure Valid : Prop where
  air : e.toAirspace.Valid
  rate : 0 < e.rent.k
  province : e.P.Honest
  inside : e.P.inside s.q
  band (x) : e.P.O.wide x → s.band (S.clock.bleed x)
  wide (z) : e.O.wide z ↔ e.rent.Wide z
  credit : e.O.credit
  dim : e.O.dim = 2 * S.clock.totalDim
  usable : e.Usable e.O.current
  portal (f) : f ∈ e.P.O.costs →
    ∀ᶠ n in atTop, ∀ x, e.toAirspace.holds n Ω x →
      f (e.portal false (e.site n x)) = f (e.P.site _ x.1) ∧
      f (e.portal true (e.site n x)) = f (e.P.site _ x.2)

end Eagle
end OAI.NumberTheory.Langlands.LatticeModifications
