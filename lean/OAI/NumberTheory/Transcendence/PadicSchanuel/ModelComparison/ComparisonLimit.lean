module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.ApproximateComparisons
import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.BoundedRealizations
import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.DistanceBounds
import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSquares

/-!
# Passing to an exact comparison

Combine approximate comparisons and pass to the limit. Arbitrarily accurate data imply
the exact four-point inequality.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

section

variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}
variable {L : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {b : MeasurementData s} {P : OperatorAdmissibility s.f}
variable {rel : Peer s L I} {x y : Scene s I} {U ε : ℝ}

namespace ApproximateComparison

variable (v : ApproximateComparison b P rel x y U ε)

private abbrev key := basic (s.wordsBase I) v.M

private lemma sync : RegistersAgree b v.key ε x (play v.A v.z) := by
  obtain ⟨_,h,c⟩ := v.arc
  exact sync_basic h c

variable [Fact L.Prime] [MatrixModels.HasSubmoduleCharts]
variable (T : Probe s L I) (cap : T.temp + T.shift ≤ U)
include cap

private lemma paired (strict : Prop) (h : T.matched rel) :
    Nonempty (Pose _ b P ε v.key v.z v.A strict T.arcScene y T.baseScene) := by
  obtain ⟨_,hy,cy⟩ := v.common
  obtain ⟨u,hu,wu⟩ := T.arc.lit b T.temp_nonneg T.shift_nonneg cap
  obtain ⟨r,hr,wr⟩ := T.base.lit b T.temp_nonneg T.shift_nonneg cap
  exact ⟨{
    G := v.C
    ok := P.incl v.okC
    same := fun _ => v.okC
    sync := sync_basic hy cy
    a := project b v.M _ u
    seat := sync_basic hu (.zero _)
    admissiblePair := b.H.pack (b.H.cold v.sized) wu
    c := project b v.M _ r
    chair := sync_basic hr (.zero _)
    warm := b.H.pack (b.H.cold v.sized) wr
    D := v.D
    okD := v.okD
    loc := v.loc
    turn := v.turn T h _ hu _ hr
  }⟩

private lemma single (strict : Prop) (ns : ¬ strict) (he : 0 < ε) :
    Nonempty (Pose _ b P ε v.key v.z v.A strict T.arcScene x T.arcScene) := by
  obtain ⟨u,hu,wu⟩ := T.arc.lit b T.temp_nonneg T.shift_nonneg cap
  exact ⟨{
    G := v.A
    ok := v.okA
    same := fun h => (ns h).elim
    sync := v.sync
    a := project b v.M _ u
    seat := sync_basic hu (.zero _)
    admissiblePair := b.H.pack (b.H.cold v.sized) wu
    c := project b v.M _ u
    chair := sync_basic hu (.zero _)
    warm := b.H.pack (b.H.cold v.sized) wu
    D := 1
    okD := P.arc.one
    loc := by
      rw [one_mul]
      exact .of_forall fun _ => .of_forall fun _ => rfl
    turn := by rw [play_one]; exact (Close.zero _).weaken he.le
  }⟩

end ApproximateComparison

private def castList (x y : Scene s I) (S T U : Probe s L I) (mix : Bool) :
    Shot → Scene s I
  | .star => x
  | .seat .left => S.arcScene
  | .seat .right => T.arcScene
  | .seat .mid => U.arcScene
  | .alt .left => if mix then x else y
  | .alt .right => y
  | .alt .mid => y
  | .chair .left => if mix then S.arcScene else S.baseScene
  | .chair .right => T.baseScene
  | .chair .mid => U.baseScene

variable [Fact L.Prime] [MatrixModels.HasSubmoduleCharts]
variable (pre : ∀ U : ℝ, 1 ≤ U → ∀ ε : ℝ, 0 < ε → Nonempty (ApproximateComparison b P rel x y U ε))
include pre

private lemma sharp {S T U : Probe s L I} {mix : Bool}
    (hs : mix = false → S.matched rel) (ht : T.matched rel) (hu : U.matched rel) :
    Sharp (s.wordsBase I) b P (castList x y S T U mix) := by
  intro ε he
  obtain ⟨v⟩ := pre (max 1 (max (S.temp + S.shift) (max (T.temp + T.shift)
    (U.temp + U.shift)))) (le_max_left ..) ε he
  refine ⟨{
    R := _
    k := v.key
    z := v.z
    admissiblePair := v.admissiblePair
    A := v.A
    ok := v.okA
    sync := v.sync
    pose := fun m => Classical.choice ?_
  }⟩
  cases m with
  | left =>
    cases mix with
    | false => exact v.paired S (by simp) _ (hs rfl)
    | true => exact v.single S (by simp) _ (by simp) he
  | right => exact v.paired T (by simp) _ ht
  | mid => exact v.paired U (by simp) _ hu

private lemma balance {θ : s.f.I → Phases}
    (spin_ok : Spinnable P) (germConj : DistanceComparison P b.H () θ) : Balance rel x y := by
  intro r g iso fixed S T U mix hs ht hu mid
  have slot := fun i => sharp pre (hs i) (ht i) (hu i)
  have slim : Slim s (s.wordsBase I) := s.bus_bdd I
  have cn := (Sharp.pi slot).cn (slim.pi _) spin_ok germConj g iso fixed mid
  simpa only [bill, LimitState.sq_packPi, castList, apply_ite₂ LimitState.sq] using cn

end

public theorem ApproximationImpliesBalance.of_submoduleCharts [MatrixModels.HasSubmoduleCharts] : ApproximationImpliesBalance := by
  intro _ _ p _ j s b L _ I _ _ P θ spin_ok germConj rel x y pre
  exact balance pre spin_ok germConj

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
