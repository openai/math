module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Chart

/-!
# Quote and leg

A quote is a counter equipped with a rule for reading its vertical fees
on every pilot call. In particular an active rig gives a quote. We also
use counters **before** rig realization, e.g. on a full palette, parts
of which need not be seen under the selected scan. Formulae can be fixed
there once and for all; only the fee-reading rule changes with the scan.

A leg is a map from an initial quote to another quote (e.g. on a rig or
even in another chamber). The map respects counter structure and matches
all the corresponding physical readings.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance

open AG Lab
variable {R R' : Roster} {S : Shape R} {T : Shape R'}
    {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type}

structure Quote (A : Ordnance S) (σ : Type) where
  q : Counter S σ
  healthy : q.Healthy
  run : A.Call → VDivR q.M.param →ₗ[ℝ] ℝ

namespace Quote

structure Leg [Finite σ] (x : A.Quote σ) (y : B.Quote τ)
    (r : A.Call → B.Call → Prop) (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) where
  map : x.q.Map y.q
  base : map.base = f
  good : map.Good
  lit : map.Lit
  run {c d} : c.Available → d.Available → r c d →
    ∀ D, y.run d (map.fee D) = x.run c D

variable [Finite σ] [Finite τ]
    {x : A.Quote σ} {y : B.Quote τ} {r : A.Call → B.Call → Prop}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}

def Leg.hom (k : x.Leg y r f) := k.good.deskHom y.healthy

end Quote

variable [Finite σ] [Finite τ]

namespace ChartBook

variable (b : A.ChartBook σ) (c : B.ChartBook τ)

def «quote» (x : A.Rig) (h : b.shelf.Active x) : A.Quote σ where
  q := b.q x
  healthy := h.healthy
  run i := i.run x

/-- Compare stamps on two books by pulling a script up both ways
from any common ancestor. On the source side the ancestor must quote
over the same ordnance and horizontal base, with legs matching on all calls.
On the target side we specify the width map and the call relation. -/
def FromBelow (r : A.Call → B.Call → Prop)
    (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (z : ℂ) (μ : b.Stamp) (ν : c.Stamp) : Prop :=
  ∀ ⦃p : A.Quote σ⦄ ⦃x y⦄ ⦃hx : b.shelf.Active x⦄ ⦃hy : c.shelf.Active y⦄
    (i : p.Leg (b.quote x hx) Eq LinearMap.id)
    (j : p.Leg (c.quote y hy) r f)
    ⦃s⦄, p.q.dir.Eligible s →
      ν y (j.hom.script s) = z * μ x (i.hom.script s)

structure Trusted (μ : b.Stamp) : Prop extends μ.Licensed where
  selfBelow : b.FromBelow b Eq LinearMap.id 1 μ μ

end ChartBook
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
