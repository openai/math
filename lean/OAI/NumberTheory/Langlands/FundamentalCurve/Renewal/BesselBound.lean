module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.TourStage
public import OAI.NumberTheory.Langlands.BallroomSetup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.DrillExists
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.DrillBeat
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.BeatTour

/-!
# Vertical renewal implies Bessel

Pass to a trimmed limit and extend the phase data using the diagonal.
A focused sequence gives a tour, hence vertical renewal and the
optimization theorem give the bound. The witness *list* (for Bessel)
is doubled up in advance to include all the images to test against.

Paper 2, renewed Bessel argument.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace

open Arith

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}

variable [LimitsAPI] [DiagonalAPI] [FormCompleteAPI] [RunnerAPI]
variable [RelAPI] [DeviationAPI] [DanceFloorAPI] [HeightAPI]
variable [VerticalAPI] [StageAPI]

theorem bessel_bound (h : l.RunSetup m) (hs : s.Valid) (c) {f} (hf : l.RegularLSC f) :
    (m.heightRep s c).Bessel f (l.slotCost f) := by
  let := h.arith
  let := h.trimmed
  -- Phase transported via diagonal.
  obtain ⟨S, _, _, a, ful, trim, _⟩ := LimitsAPI.trim UFrame.omega (fun _ => R)
  obtain ⟨_, ⟨diag⟩⟩ := DiagonalAPI.diag a.pass
  let := FormCompleteAPI.limit a
  obtain ⟨_, _, _, _, _, r⟩ := RunnerAPI.forward h hs diag
  refine bessel_of_tour (close := c) r ?_ hf
  -- Produce tours.
  intro d _ v
  have ball := h.ballroom hs c
  obtain ⟨q, A, drill⟩ := ball.drill v
  have beat := (drill.mono UFrame.omega_le_atTop).beat ball (P.place ⟨2,Nat.prime_two⟩)
  obtain ⟨_, tour, _⟩ := beat.tour (pitch_of_runner r)
  exact ⟨_,_,tour⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
