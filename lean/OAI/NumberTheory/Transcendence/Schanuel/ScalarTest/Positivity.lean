module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Active
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Holomorphic
import OAI.NumberTheory.Transcendence.Schanuel.Growth.DigitGrading
import OAI.NumberTheory.Transcendence.Schanuel.Signs.Basic
import OAI.NumberTheory.Transcendence.Schanuel.Register.Blocks

/-!
# Rim criterion for positivity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

open Signs FullRegister Metric MovingFlags

variable [MatrixAction.LocalBound]

local notation "dob" => Unit ⊕ Unit
local notation "pairSeed" => pair (marker M Unit) (W.fullTest true)

/-- Graph positivity by reinterpolating the rim.
Here the generic facts about graph are explicit. -/
theorem rosy {f : ι → ℂ → ℂ}
    (hd : ∀ i, DiffContOnCl ℂ (f i) (ball 0 1))
    (hb : ∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) :
    let G (z : ι → ClosedUnitDisc) := graph (marker _ _) (W.fullTest true) (seqGerm M.U (fun i => f i (z i)))
    HasContinuousRep G →
    (∀ z, (G z).length = (pairSeed).length) →
    (∀ z, marker _ _ ≤ G z) →
    Disc G := by
  intro G hc hl ha
  have hj := hc.disc_discExtension
  have he := hj.length_of_rim (a := (pairSeed).length) fun ζ => by rw [hc.discExtension_rim, hl]
  have hg := (Disc.const (band_marker ..)).le_of_rim hj fun ζ => by rw [hc.discExtension_rim]; exact ha _
  refine SubDisc.disc ⟨hc, ?_⟩ hl
  have hN : M.N ≤ M.width := fun _ => Nat.le_add_right ..
  have hb' := hj.lowBits hN (a := (pairSeed).length - (marker M dob).length) (fun z =>
    (length_above_step hN (hj.band z) (hg z)).trans (by rw [he]; rfl))
  let g (i : ι) (w : ℂ) := (rise (f i w)).submatrix id Sum.inr

  have iff (z : ι → ClosedUnitDisc) : G z ≤ discExtension G z ↔
      Arrow (matrixGerm M.U (fun i => g i (z i))) (W.bandTest true M.N) (lowBits M.N (discExtension G z)) := by
    have hr := small_rise (small_slope M hb z)
    rw [← flicker_rise] at hr
    change push (rise (seqGerm M.U fun i => f i (z i))) pairSeed ≤ _ ↔ _
    rw [← flicker_rise, push_le (hj.band z).lower, arrow_from_pair]
    refine (and_iff_right ((arrow_marker M ?_).weaken le_rfl (hg z))).trans
      (W.arrow_fullTest true ?_ (hj.band z) (hg z))
    · exact fun i j => hr i (.inl j)
    · exact fun i j => hr i (.inr j)
  intro z
  obtain ⟨C,hC⟩ := hb
  apply (iff z).mpr
  refine W.bandTest_iridescent (g := g) (B := max C 1) ?_ ?_ hb' (fun _ => M.quasi_q ..) ?_ z
  · rintro i (a|a)
    · exact hd i
    · exact diffContOnCl_const
  · exact fun y => .of_forall fun i => by
      rintro (a|a)
      · exact le_max_of_le_left (hC i _
          (by simpa only [mem_closedBall, dist_zero_right] using (y i).property))
      · change ‖(1:ℂ)‖ ≤ _
        rw [norm_one]; exact le_max_right _ _
  · exact fun ζ => (iff _).mp (hc.discExtension_rim ζ).ge

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
