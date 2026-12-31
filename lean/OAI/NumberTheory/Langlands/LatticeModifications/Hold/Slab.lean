module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-!
# A one-mask kitchen criterion

A slab charges a unit mass price (`pay`) for obtaining at least a
certain amount of kernel. The only continuity and lower-bound
requirements are along some widths on an inward radial segment.
One can use it with `Cuisine.Recipe` in view of the lower bound
on cut-length from revenue.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac Topology
open Supply PIT Cuisine
namespace Hold

variable {I : Type} {M : Machine I}
variable [Serre.Available.{0}]

structure Slab (U : UFrame I) (p : Lamps M) where
  wide : Qty → Prop
  pay : Qty → ℝ
  k : Qty → (a : Batch M.N) → Sb (meal U p a)

structure Slab.GoodAt (s : Station I) {p : Lamps M}
    (r : Slab s.U p) (x : Qty) : Prop where
  here : r.wide x
  near : ∀ᶠ t : ℚ in 𝓝[<] 1, r.wide (t • x)
  cont : Tendsto (fun t : ℚ => r.pay (t • x)) (𝓝[<] 1) (𝓝 (r.pay x))
  charge {w a y m c} :
    r.wide w → Swell M s w a y m c →
    c * r.pay w ≤ (len _).sb (r.k w a)
  sends {w a y m c a' y' m' c'} :
    r.wide w → Swell M s w a y m c →
    Swell M s x a' y' m' c' →
    w ≤ x → (∀ᶠ i in s.U.f, y i ≤ y' i) → ∀ (f : Tape M a a'),
      (mealMap s.U p f).push (r.k w a) ≤ r.k x a'
  through {a y m c a' y' m'} :
    Swell M s x a y m c → Swell M s x a' y' m' c →
    (∀ᶠ i in s.U.f, y i ≤ y' i) → ∀ (f : Tape M a a'),
      (mealMap s.U p f).IsIso →
      (mealMap s.U p f).push (r.k x a) = r.k x a'

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
