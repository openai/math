module

public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Image
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Scan
public import OAI.NumberTheory.Transcendence.Schanuel.Disk.System

/-!
# Recovering the center of a disk

Interface for the estimate of §K.4 of the Schanuel manuscript.
This is a single-cloud statement; arithmetic control of the readings on
each side of specialization is separate. Uses cloud, stabilization
and disk interfaces.
-/

@[expose] public noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Filter ShiftedLattice Presentation Circuit Disk CAT Window

section
variable {ι : Type} {W : Env ι}
variable [Sound] [HasCellAction] [Stabilize.{1,1}] [HasSystem] [AtHeat W]
variable {X : ThermalReg W.thermalScale}

/-- Disk hypotheses at two radii:

* `G` a W-disk, bounded in strip L about some fixed point throughout.
* On the inner circle of radius exp(−v), `G` stays close to its center.
* On the outer circle of radius exp(−u), `G` is modeled accurately by
  the reading. Note: the radius for gate evaluation is part of the reading,
  not necessarily the disk radius.
-/
structure Tracks (G : ℂ → Stable (Cell W) X) (S : ModeSeries W X) (u v L ε : ℝ) : Prop where
  hol : WHolo G (Metric.closedBall 0 1)
  bounded : ∃ D, ∀ z, ‖z‖ ≤ 1 → Strip (G z) D L
  inner : ∀ z, ‖z‖ = Real.exp (-v) → dist (G z) (G 0) ≤ ε
  outer : ∀ θ : ι → Circle, dist (G ((Real.exp (-u) : ℂ) * (limUnder W.U θ : Circle)))
    (Stable.pure (S.point θ)) ≤ ε

end

universe v

/-- The nilpotent sampling estimate. Under

* width conditions (`P` windows, `m` slots each),
* term budget (bounded gates, thin relative to the *total* number of slots),
* disk hypotheses at two radii,

**the middle innovation in the nilpotent reading approximates the disk
center, repeated to window width.**

Assembly node.
-/
class Recovery : Prop where
  estimate {ι : Type} {W : Env ι}
    [Sound] [HasCellAction] [Stabilize.{1,1}] [HasSystem] [AtHeat W]
    {X : ThermalReg W.thermalScale}
    {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)] {u v₀ L ε B a : ℝ}
    {G : ℂ → Stable (Cell W) X} {S : ModeSeries.{v} W X}
    (width : WidthOK W.thermalScale P m u v₀ L ε)
    (tuned : S.Tuned (length P m) ε B a)
    (tracks : Tracks G S u v₀ L ε)
    {p : Fin P} (hp : p.val = P/2) :
    dist (Stable.pure (cellO W (modes W m)) ⊠ G 0)
      (Stable.pure (scan p (S.nil (length P m)))) ≤ 1000*ε

end OAI.NumberTheory.Transcendence.Schanuel.Winding
