module

public import OAI.Yamabe.Continuation.SeparatingObservations
import OAI.Yamabe.Continuation.GaugeSeparation
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Manifolds.Density.NullImages

namespace OAI

namespace Yamabe.Continuation.PerturbedEquations.Observations

open Manifolds Monopole Sobolev Gauge MeasureTheory

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

private theorem chartCover_exists : Nonempty (FiniteChartCover X) := by
  let μ := Density.referenceMeasure X 4
  have hr : Module.finrank ℝ (Rn 4) = 4 := by simp
  have : IsLocallyFiniteMeasure μ := Density.ref_isLocallyFiniteMeasure X hr
  have : μ.IsOpenPosMeasure := Density.ref_isOpenPosMeasure X hr
  refine chartCover_of_measure μ ?_
  intro f u hf
  exact Density.ref_image_of_lt hr (by simp) (hf.of_le le_top)

public theorem exists_separatingFamily (m : ℕ) [HighOrder m] {Q : Bundle X SO4}
    {S : Set (Bundle X SpinGaugeGroup)}
    (hQ : Q.Regular ⊤) (hS : S.Countable) :
    Nonempty (SeparatingFamily Q S m) := by
  obtain ⟨α, hα⟩ := hQ.exists_conn
  let s : FramedCover Q := ⟨hQ, α, hα, chartCover_exists.some⟩
  exact s.separatingFamily_exists m hS

end Yamabe.Continuation.PerturbedEquations.Observations

end OAI

namespace OAI

/-!
# Readings exist
-/

namespace Yamabe.Continuation.PerturbedEquations.Observations

open Manifolds Monopole Sobolev Gauge
open Filter Topology

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

end Yamabe.Continuation.PerturbedEquations.Observations

end OAI
