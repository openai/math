module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.FourPointInequality
public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Recording
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.Reflection

/-!
# Approximate comparisons of two measurements

Give comparison data in which the arc and common states are approximated from the same
input. A third map compares the two data sets at the archimedean and finite places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

section
variable {p : Plan} {f : SelectedScales p} {X : Rack} {E : StateFamily f}

/-- Static permutation as a command. -/
abbrev whirr (f : SelectedScales p) (r : Perm X X) : PairedOperator f X :=
  PairedOperator.perm f X (fun i => r (f.n i))

def Spinnable (P : OperatorAdmissibility f) : Prop :=
  ∀ {X} (r : Perm X X), P.same.ok (whirr f r)

/-- Archimedean run of a command. -/
abbrev play (g : PairedOperator f X) (z : Family f E X) : Family f E X :=
  Family.run (fun i _ _ => g.arch i) z

end

section
variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}

/-- With left spectator register. -/
abbrev project (b : MeasurementData s) (M X : Rack) (z : b.Strip X) : Family s.f b.E (M.prod X) :=
  Family.pack (.cold _ _ _) (b.still _ z)

variable {L : ℕ} {I : Type} [Fintype I] [DecidableEq I]

structure ApproximateComparison (b : MeasurementData s) (P : OperatorAdmissibility s.f) (rel : Peer s L I)
    (x y : Scene s I) (U ε : ℝ) where
  M : Rack
  sized : j.plan.Sized M

  z : Family s.f b.E (M.prod (s.words I))
  admissiblePair : b.H.admissiblePair _ z

  A : PairedOperator s.f (M.prod (s.words I))
  okA : P.arc.ok A
  arc : ∃ u, b.Records (s.wordsBase I) x u ∧ Close ε (play A z) (project b M _ u)

  C : PairedOperator s.f (M.prod (s.words I))
  okC : P.same.ok C
  common : ∃ u, b.Records (s.wordsBase I) y u ∧ Close ε (play C z) (project b M _ u)

  D : PairedOperator s.f (M.prod (s.words I))
  okD : P.arc.ok D
  loc : A.EventuallyEqLocal (D * C)
  turn (T : Probe s L I) : T.matched rel →
    ∀ u, b.RecordsWithin (s.wordsBase I) U T.arcScene u →
    ∀ v, b.RecordsWithin (s.wordsBase I) U T.baseScene v →
      Close ε (play D (project b M _ v)) (project b M _ u)

end

/-- Arbitrarily good previews with reflective foil imply balance. -/
def ApproximationImpliesBalance : Prop :=
  ∀ [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
    {s : MeasurementStage j} (b : MeasurementData s)
    {L : ℕ} [Fact L.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (P : OperatorAdmissibility s.f) (θ : s.f.I → Phases),
    Spinnable P → DistanceComparison P b.H () θ →
    ∀ (rel : Peer s L I) (x y : Scene s I),
      (∀ U : ℝ, 1 ≤ U → ∀ ε : ℝ, 0 < ε → Nonempty (ApproximateComparison b P rel x y U ε)) →
      Balance rel x y

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
