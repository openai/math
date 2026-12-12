module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.RationalVolume
public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.ModelConvergence
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelection
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.FiniteVolumes
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Volume

/-!
## Edge guarantees

Upper bound with small norm. Lower bound with port-dimension constraint.
See also `SectorLimitLaws` (existence of cold Scopes and generic price/volume
convergence including conditioned samples). The prices there are
cool by `Scope.legal` and `FlagTests.Cool.of_supported`.

`FiniteEdge` is an assembly node to these results; access e.g. by
`(FiniteEdge.local_edge g hg s hs).realize`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

open ExactCosts EmbeddingLaw Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped ProbabilityTheory
attribute [local instance] Arith.primes_fact

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {S : Set RPlace}

open FlagTests

lemma Scope.cool {D : Roof K S} {e : EvaluationWindow K} (d : Scope D e) (i) :
    Cool D (d.sample i).2 :=
  Cool.of_supported (d.legal i)

variable {X : Type} [Fintype X] [Nonempty X]

structure LocalEdge (g : Gen X) (s : g.portLayout.port → ℝ) : Prop where
  measurable (side : Side) (v : RPlace) (t : ℝ) :
    Measurable (heat g s side : Warm v t → ℝ)
  bounded (side : Side) (v : RPlace) (t : ℝ) :
    ∃ C, ∀ P : Warm v t, |heat g s side P| ≤ C
  realize (o : Wheel) {v : RPlace} {P : Warm v o.t} (h : Matches o.fire o.price P)
      (d : g.portLayout.port → ℂ) (hp : g.portLayout.net.Pure d)
      (hn : ∀ j, d j ≠ 0) (hd : ∀ j, o.t * Real.log (o.v (d j)) = s j) :
    o.vol (tray g d hn) = heat g s o.side P
  gap (side : Side) {s' : g.portLayout.port → ℝ} (hs' : IsScore g.portLayout.net s')
      (b : ℝ) (hb : ∀ j, s j - s' j ≤ b)
      {v : RPlace} {t : ℝ} (P : Warm v t) :
    heat g s side P - heat g s' side P ≤ b

structure ArithmeticEdge (D : Roof K S) (g : Gen X) (s : g.portLayout.port → ℝ) : Prop where
  simultaneous {e : EvaluationWindow K} (d : Scope D e) (side : Side) :
    Tendsto (fun i => heat g s side (d.sample i).2) d.U
      (𝓝 (g.coldVolume D.bench.z side s))
  upper_arch (hn : eu (vec g.mat) ^ 2 ≤ 2 * Fintype.card X)
      (side : Side) {t : ℝ} {P : Warm none t} (hp : Cool D P) :
    heat g s side P ≤ g.coldVolume D.bench.z side s + t/2 * Real.log 2
  upper_finite {v : RPlace} (hv : v ≠ none)
      (hn : ∀ q : ℚ, ∀ i j, g.mat i j = q → ‖(q : completedAt v)‖ ≤ 1)
      (side : Side) {t : ℝ} {P : Warm v t} (hp : Cool D P) :
    heat g s side P ≤ g.coldVolume D.bench.z side s
  lower (hn : eu (vec g.mat) ^ 2 ≤ 2 * Fintype.card X)
      (hi : ∀ i j, IsIntegral ℤ (g.mat i j))
      (hc : Fintype.card g.portLayout.port ≤ 2 * Fintype.card X)
      (side : Side) {v : RPlace} (hv : v ∈ S)
      {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    g.coldVolume D.bench.z side s - 8 * (a + t) - t^2 * Real.log (Fintype.card X) / a ≤
      ∫ z, heat g s side z.2 ∂((D.sheet t ht).joint v hv)

class FiniteEdge : Prop where
  icicle : SectorLimitLaws
  local_edge {X : Type} [Fintype X] [Nonempty X] (g : Gen X)
    (hg : InMat ⊥ g.mat) (s : g.portLayout.port → ℝ) (hs : IsScore g.portLayout.net s) :
    LocalEdge g s
  arithmetic {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {S : Set RPlace}
    (D : Roof K S) {X : Type} [Fintype X] [Nonempty X] (g : Gen X)
    (hg : InMat ⊥ g.mat) (s : g.portLayout.port → ℝ) (hs : IsScore g.portLayout.net s) :
    ArithmeticEdge D g s

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
