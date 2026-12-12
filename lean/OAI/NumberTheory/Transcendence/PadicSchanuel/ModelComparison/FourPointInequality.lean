module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.SubmoduleValuation
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.FiniteProduct

/-!
# The mixed four-point inequality

A midpoint in the arc measurement yields an inequality whose distances can use both the
arc and common measurements. This is the hypothesis for the later mixed length bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis MatrixModels OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

variable [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {job : CalibrationProblem p}
variable (s : MeasurementStage job) (L : ℕ) (I : Type) [Fintype I]

abbrev Scene := Register s.batch s.band I

/-- Wire subgroups, static. -/
abbrev Seat := ∀ n, Port L (s.bits n) I

/-- Relation pairing arc seats with common seats.
Argument order arc first. -/
abbrev Peer := Seat s L I → Seat s L I → Prop

/-- One seat request. `arc` is always meaningful;
`base` is its common coordinate when used. -/
structure Probe where
  arc : Seat s L I
  base : Seat s L I
  temp : ℝ
  shift : ℝ
  temp_nonneg : 0 ≤ temp
  shift_nonneg : 0 ≤ shift

/-- Packed slot bus permutation (static). -/
abbrev Pivot (r : ℕ) := ∀ n, Equiv.Perm (Fin r → ComplexDigits (s.bits n) I)

variable {s L I} {r : ℕ}

abbrev Seat.pull (S : Seat s L I) : ∀ i, Port L (s.band i) I := fun i => S (s.f.n i)

/-- The real measurement of a submodule in a scene. -/
abbrev Seat.score (S : Seat s L I) (x : Scene s I) := valAt x S.pull

abbrev Seat.read (S : Seat s L I) (t : ℝ) : Scene s I :=
  reading s.batch S.pull t

abbrev Pivot.pull (g : Pivot s I r) :
    ∀ i, Equiv.Perm (Fin r → ComplexDigits (s.band i) I) :=
  fun i => g (s.f.n i)

namespace Probe

abbrev arcScene (P : Probe s L I) : Scene s I :=
  (P.arc.read P.temp).shift P.shift

abbrev baseScene (P : Probe s L I) : Scene s I :=
  (P.base.read P.temp).shift P.shift

abbrev matched (P : Probe s L I) (rel : Peer s L I) :=
  rel P.arc P.base

end Probe

abbrev stack (P : Fin r → Probe s L I) :=
  LimitState.packPi (fun j => (P j).arcScene)

/-- Balancing inequality. `x` arc state, `y` common state.
`mixed j = true` for using the arc presentation in that slot.
-/
def Balance (rel : Peer s L I) (x y : Scene s I) : Prop :=
  ∀ r (g : Pivot s I r),
    s.batch.QuasiAdditiveEquiv g.pull →
    LimitState.relabel g.pull (LimitState.packPi (fun _ => x)) = LimitState.packPi (fun _ => x) →
    ∀ (P Q M : Fin r → Probe s L I) (mixed : Fin r → Bool),
      (∀ j, mixed j = false → (P j).matched rel) →
      (∀ j, (Q j).matched rel) →
      (∀ j, (M j).matched rel) →
      stack M = LimitState.geo (LimitState.relabel g.pull (stack P)) (stack Q) CAT.halfTime →
      ∑ j, y.sq (M j).baseScene ≤
        (∑ j, if mixed j then x.sq (P j).arcScene else y.sq (P j).baseScene) / 2 +
        (∑ j, y.sq (Q j).baseScene) / 2 -
        (LimitState.relabel g.pull (stack P)).sq (stack Q) / 4

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
