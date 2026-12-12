module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.TrialTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CroppedPhase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.Heat
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.LatticeAttainment
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.InnerCost
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.SquareLatticeProof

/-! # Broadcasting from knot readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic
open scoped UpperHalfPlane
open scoped OAI.NumberTheory.Transcendence.Schanuel

open StateSpace
open scoped Alphabet Classical

private theorem billing [StateLaws] [Arena.Facts] [MeasurableDiskLaws] [ThetaGates.Edge.{1}]
    [Digit] {ι : Type} [Fintype ι] (t : Therm) (q : Query ι) (C : ℝ)
    (toll : ℝ → ℝ) :
    ∃ D b, ∀ {k ε : ℝ}, 1 ≤ k → ε * width (Labels (dark ι k)) ≤ 1 →
      ∀ (j : Circle → Labels (dark ι k) → Plane ℤ),
        Measurable j → Brief j k C → Trial k C ε (sparkStart k q) (heads j) →
        ∀ (A : Arena) [A.FlagInterpolation] [A.Fold] (m : Meter A), m.Laws k toll →
          Kindle m t k q (ThetaGates.center (fun ζ => reading A t (j ζ))) D b := by
  let d := sameDay t 1 0 C 0 toll 2
  let D := max d (max (t.width*C) (t.width^2*C))
  refine ⟨D, kindleFee toll t (max 1 ‖q‖) D, ?_⟩
  intro k ε hk low j hj brief trial A _ _ m L
  let X := Labels (dark ι k)
  let p : A X := (dark _ k).step A t 0
  have cold : p = A.anchor _ t.l := Heat.step_dark _
  let b ζ := reread A t.l t.u (j ζ)
  have hs : Simple b := bubble t hj id
  let w := ThetaGates.center b
  refine L.kindle (le_max_left ..) (le_max_right ..) (toSeed _ ?_ ?_ ?_)
  · have body := heats_body (A := A) (ι := ι) (t := t) (depth k)
    exact center_body hs body.closed body.geoconvex body.wClosed (fun _ => heats_reading _)
  · have bud : Budget (fun ζ => shannon (j ζ)) (Real.log k + C) :=
      brief.buds _
    constructor
    · change A.length w - A.length p ≤ _
      apply center_length hs
      refine ((bud.mul t.width_nonneg).mono ?_).weaken ?_
      · intro ζ
        rw [cold,A.length_anchor]
        unfold b reread
        rw [A.length_shift, A.length_read _ (sub_nonneg.mpr t.le), add_sub_cancel_right]
        exact le_rfl
      · rw [mul_add]
        exact add_le_add le_rfl ((le_max_left ..).trans (le_max_right ..))
    · change dist w p ^ 2 ≤ _
      apply center_sq hs p
      refine ((bud.mul (sq_nonneg t.width)).mono ?_).weaken ?_
      · intro ζ
        rw [cold, ← reread_const t.le ()]
        unfold b
        rw [dist_reread t.le Refines.const, shannon_const, sub_zero]
        exact le_rfl
      · rw [mul_add]
        exact add_le_add le_rfl ((le_max_right ..).trans (le_max_right ..))
  · have ok := L.sparkTrial t trial hk low id (z := ask q) (fun _ => rfl) hs
      (fun _ _ _ h => h) 2
    exact ok.mono le_rfl (le_max_left ..)

theorem Broadcast.of_prerequisites [StateLaws] [Arena.Facts] [MeasurableDiskLaws] [ThetaGates.Edge.{1}] :
    Broadcast where
  bounded q _ i := LatticeScaling.proof.bound _ (norm_ask ..)
  applies := by
    intro _ ι _ t q C toll
    obtain ⟨D,b,h⟩ := billing t q C toll
    refine ⟨D,b, ?_⟩
    intro k R ε hk low v qk
    exact h hk low v.knot v.knot_meas qk.brief (trial hk qk.fair)

theorem LatticeSeedBounds.of_prerequisites [StateLaws] [Arena.Facts] [MeasurableDiskLaws] [ThetaGates.Edge.{1}] :
    LatticeSeedBounds := by
  intro _ ι _ t q C toll
  obtain ⟨D,b,h⟩ := billing t q C toll
  refine ⟨D,b, ?_⟩
  intro k hk j v
  obtain ⟨ε,he,-,low⟩ := shrinkBudget (width (Labels (dark ι k))) zero_lt_one
  exact h hk low j v.1 v.2.1 (v.trial hk he)

theorem Beacons.of_prerequisites [Broadcast] [EntropyReadingBounds] : Beacons where
  obtains := by
    intro _ ι _ t q
    obtain ⟨C,h⟩ := EntropyReadingBounds.truncated ‖q‖
    choose D b g using Broadcast.applies t q C
    refine ⟨D,b, ?_⟩
    intro A _ _ k hk
    let X := Labels (dark ι k)
    obtain ⟨ε,he,-,low⟩ := shrinkBudget (width X) zero_lt_one
    obtain ⟨_,v,f⟩ := h k hk _ (Broadcast.bounded q) he
    exact ⟨land A t v, fun m toll L => g toll hk low _ f A m L⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
