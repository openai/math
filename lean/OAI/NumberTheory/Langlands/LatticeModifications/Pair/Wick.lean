module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PowerAPI

/-!
# Calibration kit on a single faster system

Criterion at each component of a speed comparison. `Wick d V`
means the faster engine `d` admits narrow probes for small charge
deformations in the direction space `V`.

Example: take one Illumination station, at the desired price/grid.
Its direction space `Calibration.dir` uses the action through the
chosen horizontal comparison. See the Wick construction for that case.

`UsesFuel` expresses a comparison and pullback norm condition
on a slower system charge (at a station, i.e. a positive grid).
For that condition this speed comparison may range over arbitrary
ones, not a chosen repeat.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG Calibration

variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H]
variable {s : Format}

/-- Goal for a faster system engine d at a price/grid.
`V` a submodule of real charge directions at its price.
(Numeric constants here reflect absolute calibration radius.) -/
structure Wick {C : TriCat.{0}} (d : Device H s C) (V : Submodule ℝ (C → ℝ)) : Prop where
  engine : d.engine.Good
  current : Current H
  spark ⦃ψ⦄ : ψ ∈ V → Bound d.price ψ (1/100) →
    Spark d.action d.price (fun X => (d.price.Z X).re + ψ X)

variable [TensorMeasured H]
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {b : Base (U.ranked (fun _ => H)).cat}

/-- A fuel supply for χ, cost-bound L.

* Any exact faster comparison on this price/grid, with natural
  line/box comparison `Accel`. `K`: bounded price ultraproduct.
* Component directions bounded by L in mass norm.
* χ received: pullback through this comparison of the charge
  limit on the faster side, i.e. ultralimits computed using
  representatives.
-/
def UsesFuel (x : Station b s) (χ : b.cat → ℝ) (L : ℝ) : Prop :=
  ∃ (C : I → DGCat.{0}) (_ : ∀ i, Stable (C i))
    (d : ∀ i, Device H s (C i).triCat)
    (V : ∀ i, Submodule ℝ ((C i).triCat → ℝ)),
    (∀ i, Wick (d i) (V i)) ∧
    ∃ (K : BUP U C) (a : Accel (A := fun _ => H) x K d),
      a.Good ∧ (∃ θ, a.Realizes θ) ∧
      ∃ ψ, (∀ i, ψ i ∈ V i ∧ Bound (d i).price (ψ i) L) ∧ a.Receives χ ψ

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
