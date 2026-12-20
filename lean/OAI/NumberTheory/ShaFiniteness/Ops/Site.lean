module

public import OAI.NumberTheory.ShaFiniteness.Flags.Meter

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Ops
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

/-- Common price rules; shared also by certain averaged prices. -/
structure PriceLaw {V X : Type*} [Fintype V] [Flags X]
    (w : V → ℝ) (meter : Meter X) (price : (V → X) → X) : Prop where
  zero : price 0 = 0
  lip (x y) : dist (price x) (price y) ≤ ∑ v, w v * dist (x v) (y v)
  mono : Monotone price
  cash (x : V → X) (r : V → ℝ) :
    price (fun v => shift (x v) (r v)) = shift (price x) (∑ v, w v * r v)
  trace (x) : len (price x) = ∑ v, w v * len (x v)
  act (x : V → X) (g : Gate) :
    price (fun v => meter.act g (x v)) = meter.act g (price x)
  diag (z : Chamber) : price (fun _ => meter.eval z) = meter.eval z

variable [FlagTheory.{1}]

/-- Interface between operations on folded squares and tensorization.
The site is a projection of a model — we will simultaneously retain
the entire model for arithmetic use. `X` consists of all the flags
of a normalized rank lattice `L`. -/
structure Site {V : Type} [Fintype V] (w : V → ℝ) (B : Type) where
  w_pos : ∀ v, 0 < w v
  w_sum : ∑ v, w v = 1
  budget : B → ℝ
  budget_nonneg : ∀ b, 0 ≤ budget b
  L : Type 1
  [rankLat : RankLat L]
  total_one : total L = 1
  meter : Meter (F L)
  price : (V → F L) → F L
  aux : F L → F L

  law : PriceLaw w meter price
  /-- Derived form of the increment bound on disjoint blocks. -/
  price_inc {I J : Set ℕ} (h : Disjoint I J) (c d : V → Chamber)
      (hc : ∀ v, (c v).On I) (hd : ∀ v, (d v).On J) :
    size (price (meter.eval ∘ c)) ^ 2 ≤
      pair (price (fun v => cadd (meter.eval (c v)) (meter.eval (d v))))
        (price (meter.eval ∘ c))

  aux_act (x) (g : Gate) : aux (meter.act g x) = meter.act g (aux x)
  aux_size (x) : size (aux x) ≤ size x
  aux_asymptote (x) : Tendsto (fun t : ℝ => dil t⁻¹ (aux (dil t x))) atTop (𝓝 x)

attribute [instance] Site.rankLat

namespace Site
variable {V : Type} [Fintype V] {w : V → ℝ} {B : Type}
variable (s : Site w B)

/-- Flags at this site. -/
abbrev X := F s.L

theorem normalized : rate s.X = 1 := (rate_F s.L).trans s.total_one

/-- The price of a chamber tuple. -/
def atom (c : V → Chamber) : s.X := s.price (s.meter.eval ∘ c)

/-- The auxiliary twists will be required for these terms. -/
inductive Term (I : Set ℕ) : s.X → Prop
  | zero : Term I 0
  | atom (c : V → Chamber) (hc : ∀ v, (c v).On I) : Term I (s.atom c)
  | shift {x} : Term I x → (a : ℝ) → Term I (shift x a)
  | dil {x} : Term I x → (a : ℝ) → Term I (dil a x)
  | sup {x y} : Term I x → Term I y → Term I (x ⊔ y)
  | inf {x y} : Term I x → Term I y → Term I (x ⊓ y)

end Site
end OAI.NumberTheory.ShaFiniteness.Ops
