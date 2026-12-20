/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.TrayPage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096
variable {plain : Bool}

namespace Plates
variable (z : Plates plain)

/-- Cold relation: `ev(v) = A ev(u)` on sections of widths `y` and `x`
(`u` first, `v` second). -/
def MM (s : Slot) (x y : ℝˢ) (A : z.branch) : z.C.Zone (Knobs.prod z.w z.w) :=
  (((z.ev s x).prod (z.ev s y)).preimage (z.br s A).graph).zone

/-- Lens-free mask leakage: the branch escape from canonical into separated. -/
def escape (s : Slot) (p : HPrime) (q : ℕˢ) (A : z.branch) :=
  let c := z.unwind p q .canon
  let m := z.unwind p q .sep
  let U := (z.changeY s p c m).range
  ((z.brY s p m m A).image U).leak U

/-- Operation on a cold two-wire zone. Double-bar reduce → section context
  (both components) → double slot → tray restriction and pour. -/
def emit (s : Slot) (p : HPrime) (q : ℕˢ) (x y : ℝˢ) (m n : Mode)
    (U : z.C.Zone (Knobs.prod z.w z.w)) : (z.Y s p m ×ₕ z.Y s p n).Sub :=
  ((z.pour s p q m).prod (z.pour s p q n)).image <|
  ((z.tray s p q m).inc.prod (z.tray s p q n).inc).preimage <|
  ((z.ey₂ s p x).prod (z.ey₂ s p y)).image <|
  (z.V₂ x p ×ₕ z.V₂ y p).hull (z.red₂ p U)

@[legal] theorem legal_MM : Legal z.MM := by unfold MM; legal
@[legal] theorem legal_escape : Legal z.escape := by unfold escape; legal
@[legal] theorem legal_emit : Legal z.emit := by unfold emit; legal

end Plates

/-- Specialization: `emit` sends cold relation `MM` to (a subobject of)
the hot graph. -/
class MaskPage (z : Plates plain) : Prop where

  emit_MM {s p q x y m n A} :
    z.Live s → z.Has p → z.Seat q → z.Width x → z.Width y → z.Valid m → z.Valid n →
    z.CheapB A → z.FliesB s p m n A →
    z.emit s p q x y m n (z.MM s x y A) ≤ (z.brY s p m n A).graph

namespace Plates
export MaskPage (emit_MM)
end Plates

namespace Params
variable (z : Params)

/-- Single common prime exponent for clearing local separation into canonical. -/
@[internal] def booking : ℕˢ :=
  ★[w := z.floorWide, n := z.n](⌈w * n⌉₊)

/-- Single common multiplier. -/
@[internal] def bookingNum : ℕˢ :=
  ★[ps := z.primes, e := z.booking](∏ p ∈ ps, p.val ^ e)

@[internal] def booked (A : z.branch) : z.branch :=
  z.vert (z.natMat z.bookingNum) * A

end Params

/-- Requisite mask prices in final stations, i.e. unit mass. -/
class PricePage (z : Plates true) : Prop where
  ht_ev {s x} :
    z.Live s → z.Wide x →
    z.height (z.ev s x).ker.zone ≤ z.G.res (x*s.nu + z.K0 * s.self)
  ht_MM {s x y A} :
    z.Live s → z.Wide x → z.Wide y →
    z.Dyad s → z.OkB A → (x + z.htB A + z.logSize z.bookingNum ≤ₐ[z.sharp.v] y) →
    z.height (z.MM s x y (z.booked A)) ≤ z.G.res (y*s.nu + z.K0 * s.self)

namespace Plates
export PricePage (ht_ev ht_MM)
end Plates

end OAI.NumberTheory.RankCircuits.Square
