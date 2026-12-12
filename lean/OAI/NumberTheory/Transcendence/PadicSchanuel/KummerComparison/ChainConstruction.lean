module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.RaisingOperators
public import OAI.NumberTheory.Transcendence.Schanuel.Swap.Criterion
public import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws
import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.ShearConstruction

/-!
# Initialization of graded Tate profiles

Controlled grade-raising operators realize the permutations required by the recovery
criterion. This proves the recording admissibility condition for graded Tate profiles.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison
open Filter Matrix OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Presentation MatrixModels

section
variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j} {b : MeasurementData s}

lemma TracesWithSmallDisplacement.armed {X M : Rack} {y : b.Strip X} {ε : ℝ} {e}
    (h : TracesWithSmallDisplacement b X M y ε e) :
    Chain.HasStabilizedApproximation s.w M (b.still X y) ε e := by
  obtain ⟨g,d,h⟩ := h
  refine ⟨_,d,h.mono fun _ hi _ _ => hi.1,h.mono fun _ hi _ _ => ?_⟩
  simp only [Equiv.pmat_prodCongr, Equiv.pmat_refl]
  exact hi.2

end

public theorem TateChainInitialization.of_raisingOperators [RaisingOperators] [Swap.RecoveryCriterion]
    [HasMatrixPermutationModels] [DigitScale.Facts] : TateChainInitialization where
  start := by
    intro p _ _ j s _ b L _ q m d bound y h
    refine Chain.admissiblePair_of_raisingOperators bound h ?_
    intro ε he
    obtain ⟨M,size,hg⟩ := RaisingOperators.make b q m d bound h ε he
    refine ⟨M, size, fun k => ?_⟩
    obtain ⟨g,hg,hstep,ha⟩ := hg k
    exact ⟨g, ha.armed, Eventually.of_forall fun i => ⟨hg i,hstep i⟩⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison
