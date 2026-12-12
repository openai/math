module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.MetricClosure
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellSum
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Operations

/-!
# Archimedean specializations

Preservation of Hall in Cell. See also `Zone.mem_range_toCell`.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

namespace Room.Cured
variable {ι : Type} [Hot] {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
    {X Y : ThermalReg (b.env s p).thermalScale}
    {x : Cell (b.env s p) X} {y : Cell (b.env s p) Y} {M : Mats Y.toFrame X}
    {σ : Kind} {r : ℝ}

local notation "F" => PriceSystem.arch b s p

lemma of_pushes (hx : Room.Cured (C := F) (X := X) σ x.point) (h : Pushes x y M) :
    Room.Cured (C := F) (X := Y) σ y.point := by
  apply Room.settled_iff.mp
  change Settled (C := F) (X := Y) σ y.val
  rw [← h.push]
  apply hx.settled.push Y h.peer.fits M h.surj InMats.top
  have k := y.same
  rw [← h.push] at k
  exact k

lemma of_pulls (hy : Room.Cured (C := F) (X := Y) σ y.point) (h : Pulls x y M) :
    Room.Cured (C := F) (X := X) σ x.point := by
  apply Room.settled_iff.mp
  change Settled (C := F) (X := X) σ x.val
  rw [← h.pull]
  apply hy.settled.pull X h.peer.back M h.inj InMats.top
  have k := x.same
  rw [← h.pull] at k
  exact k

lemma floats (hx : Room.Cured (C := F) (X := X) σ x.point)
    (h : BoundedSurj (b.env s p).thermalScale X Y M r) : Room.Cured (C := F) (X := Y) σ (h.push x).point :=
  hx.of_pushes (h.pushes x)

lemma buoys (hy : Room.Cured (C := F) (X := Y) σ y.point)
    (h : BoundedInj (b.env s p).thermalScale X Y M r) : Room.Cured (C := F) (X := X) σ (h.pull y).point :=
  hy.of_pulls (h.pulls y)

lemma plus (hx : Room.Cured (C := F) (X := X) σ x.point)
    (hy : Room.Cured (C := F) (X := Y) σ y.point)
    (h : ComparableDims (b.env s p).thermalScale X Y) :
    Room.Cured (C := F) (X := X.combine Y) σ (x.plus y h).point :=
  Room.settled_iff.mp (hx.settled.stack_of_same hy.settled (x.plus y h).same)

end Room.Cured
end OAI.NumberTheory.Transcendence.PeriodBounds
