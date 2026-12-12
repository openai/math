module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.CoincidentFrames
public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Recording
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixPermutations

/-!
# Split Tate profiles with cyclotomic markings

We transfer a split profile to an arithmetic marking whose diagonal relabeling
may depend on the refined index. We formulate the recording admissibility
conditions for general split profiles and for profiles graded along a chain.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison

open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration MatrixModels MovingFlags Matrix OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p}

/-- Cyclotomy data of the selected embeddings. -/
structure CyclotomicMarking (s : MeasurementStage j) (L : ℕ) where
  ζ : ℕ → ℂ
  primitive (n) : IsPrimitiveRoot (ζ n) (L ^ MatrixModels.depth L (s.bits n))
  χ (i) : (MatrixModels.R L (s.band i))ˣ
  agree : ∀ᶠ i in s.f.V, ∀ᶠ b in cloud,
    s.f.σ i () b (ζ (s.f.n i)) =
      Complex.exp (2 * Real.pi * Complex.I / ((L ^ MatrixModels.depth L (s.band i) : ℕ) : ℂ)) ^
        (χ i).val.val

variable {s : MeasurementStage j} {L : ℕ}
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Measured in the geometric marking (no cyclotomic twist). -/
abbrev geometricTateProfile (s : MeasurementStage j) (wt degree : I → ℕ) : Register s.batch s.band I :=
  s.m.x (coincidentProfile wt degree 1)

/-- From geometric to arithmetic marking. -/
abbrev markingChange (q : CyclotomicMarking s L) (degree : I → ℕ) (i : s.f.I) :
    GL I (MatrixModels.R L (s.band i)) :=
  beam degree (q.χ i)⁻¹

abbrev arithmeticTateProfile (q : CyclotomicMarking s L) (wt degree : I → ℕ) : Register s.batch s.band I :=
  LimitState.relabel (fun i => fly (markingChange q degree i)) (geometricTateProfile s wt degree)

section
variable (s : MeasurementStage j) {wt degree : I → ℕ}

lemma coincidentProfile_one_tame (hw : ∀ i, wt i ≤ s.N) (hd : ∀ i, degree i ≤ wt i)
    (d : WeightScale s.K) :
    (coincidentProfile wt degree 1).ScaledTame d s.S s.N :=
  coincidentProfile_tame s.m.midscale hw (fun i => (hd i).trans (hw i)) (by
    rw [WeightScale.dress, mul_one, inv_mul_cancel]
    exact LogScale.Guard.one)

lemma geometricTateProfile_band (hw : ∀ i, wt i ≤ s.N) (hd : ∀ i, degree i ≤ wt i) :
    (geometricTateProfile s wt degree).Band 0 1 :=
  s.m.bandDial (coincidentProfile_one_tame s hw hd s.K.dial)

lemma geometricTateProfile_length (hw : ∀ i, wt i ≤ s.N) (hd : ∀ i, degree i ≤ wt i) :
    (geometricTateProfile s wt degree).length = algebraMap ℝ _
      (2 * ((s.R : ℝ) * Fintype.card I + ∑ i, ((wt i : ℝ) - degree i))) := by
  rw [geometricTateProfile, s.m.lengthDial (coincidentProfile_one_tame s hw hd s.K.dial), coincidentProfile_degreeSum]

variable {s} [HasMatrixPermutationModels] [Fact L.Prime]
variable (q : CyclotomicMarking s L)

lemma markingChange_quasiAdditiveEquiv (degree : I → ℕ) : s.batch.QuasiAdditiveEquiv (fun i => fly (markingChange q degree i)) :=
  MatrixModels.CompatibleRadixScale.quasi_fly ⟨s.weight_tendsto,_,s.width_tendsto⟩ _

lemma arithmeticTateProfile_band (hw : ∀ i, wt i ≤ s.N) (hd : ∀ i, degree i ≤ wt i) :
    (arithmeticTateProfile q wt degree).Band 0 1 :=
  (geometricTateProfile_band s hw hd).relabel (markingChange_quasiAdditiveEquiv q _)

lemma arithmeticTateProfile_length (hw : ∀ i, wt i ≤ s.N) (hd : ∀ i, degree i ≤ wt i) :
    (arithmeticTateProfile q wt degree).length = algebraMap ℝ _
      (2 * ((s.R : ℝ) * Fintype.card I + ∑ i, ((wt i : ℝ) - degree i))) :=
  (LimitState.length_relabel (markingChange_quasiAdditiveEquiv q _) _).trans (geometricTateProfile_length s hw hd)

end

/-- Every arithmetic Tate profile has admissible recordings. -/
class SplitTateInitialization : Prop where
  start {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j}
    [Recenter.Laws] (b : MeasurementData s) {L : ℕ} [Fact L.Prime] (q : CyclotomicMarking s L)
    {I : Type} [Fintype I] [DecidableEq I] {wt degree : I → ℕ}
    (hw : ∀ i, wt i ≤ s.N) (hd : ∀ i, degree i ≤ wt i) :
    b.AllRecordingsAdmissible (s.wordsBase I) (arithmeticTateProfile q wt degree)

/-- The admissibility condition restricted to a chain with degrees zero through `d`. -/
class TateChainInitialization : Prop where
  start {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j}
    [Recenter.Laws] (b : MeasurementData s) {L : ℕ} [Fact L.Prime] (q : CyclotomicMarking s L)
    (m d : ℕ) (bound : m + d ≤ s.N) :
    b.AllRecordingsAdmissible (s.wordsBase (Fin (d+1))) (arithmeticTateProfile q (fun i => m + i.val) Fin.val)

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison
