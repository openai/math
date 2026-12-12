module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.SplitTateProfiles
public import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Approximation

/-!
# Grade-raising operators for Tate profiles

An arithmetic approximation of an involution is controlled both in its displacement of
the recorded state and in its approximation error. These involutions send vectors with
unit leading coordinate in one grade to such vectors in the next grade.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison
open Filter Matrix OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Presentation MatrixModels
open scoped Kronecker Matrix.Norms.L2Operator

/-- v leads through ℓ (triangular support with unit leading coefficient). -/
def HasLeadingUnitAt {d : ℕ} {R : Type} [CommRing R] (ℓ : Fin (d+1)) (v : Fin (d+1) → R) : Prop :=
  IsUnit (v ℓ) ∧ ∀ k, ℓ < k → v k = 0

section
variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j}

/-- An arithmetic gate with modes leaves y nearly untouched;
it traces the prescribed permutations. Modes on the left throughout. -/
def TracesWithSmallDisplacement (b : MeasurementData s) (X M : Rack) (y : b.Strip X) (ε : ℝ)
    (e : ∀ i n, Equiv.Perm (X (s.f.n i) n)) : Prop :=
  ∃ g : ∀ i, (M.prod X).post j.plan (s.f.n i) ⇝ (M.prod X).post j.plan (s.f.n i),
    Pairing.Drives s.f s.w (M.prod X) (fun i _ _ => g i) ∧
      ∀ᶠ i in s.f.V,
        let z := StateLimit.cold (b.engine i) (M.post j.plan (s.f.n i)) ⊠ y i
        dist (run (g i) z) z ≤ ε ∧
        PathCalibration.ExpClose (j.plan.sky (s.f.n i)) (g i).mat (fun n => 1 ⊗ₖ (e i n).pmat ℂ)

/-- For each step there is a gate as above, tracing a wire involution
advancing the leading grade by one. -/
def HasGradeRaisingOperators (b : MeasurementData s) (L d : ℕ)
    (y : b.Strip (s.words (Fin (d+1)))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M, j.plan.Sized M ∧
    ∀ k : Fin d, ∃ g : ∀ i, GL (Fin (d+1)) (MatrixModels.R L (s.band i)),
      (∀ i, g i * g i = 1) ∧
      (∀ i v, HasLeadingUnitAt k.castSucc v → HasLeadingUnitAt k.succ ((g i).val *ᵥ v)) ∧
      TracesWithSmallDisplacement b (s.words (Fin (d+1))) M y ε
        (fun i n => Equiv.arrowCongr (.refl (OAI.NumberTheory.Transcendence.Schanuel.Calibration.Site n)) (fly (g i)))

end

class RaisingOperators : Prop where
  make {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j}
    [Recenter.Laws] (b : MeasurementData s) {L : ℕ} [Fact L.Prime] (q : CyclotomicMarking s L)
    (m d : ℕ) (bound : m + d ≤ s.N)
    {y} (h : b.Records (s.wordsBase (Fin (d+1))) (arithmeticTateProfile q (fun i => m + i.val) Fin.val) y) :
    HasGradeRaisingOperators b L d y

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison
