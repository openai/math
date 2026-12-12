module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.IntegerBand
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Scalar
public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Defs
import OAI.NumberTheory.Transcendence.Schanuel.Register.UnitScalars

/-!
# Active and Maxwell
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

open FullRegister MovingFlags

theorem seed_band : (W.fullTest s).Band 0 1 := W.day_band s (broad_N M)

theorem seed_above : marker _ _ ≤ W.fullTest s := W.day_above s (broad_N M)

theorem seed_low : lowBits M.N (W.fullTest s) = W.bandTest s M.N :=
  W.day_low s (broad_N M)

theorem arrow_fullTest {α : Type} [Finite α] {g : Matrix α Unit (UltraGerm M.U ℂ)} (hg : M.Small g)
    {y : FullRegister M α} (hy : y.Band 0 1) (hy' : marker _ _ ≤ y) :
    Arrow g (W.fullTest s) y ↔ Arrow g (W.bandTest s M.N) (lowBits M.N y) := by
  rw [arrow_low_iff (show M.N ≤ M.width from fun i => Nat.le_add_right ..) hg (W.seed_band s) hy
    (W.seed_above s) hy', seed_low]

variable [MatrixAction.LocalBound]

theorem seed_maxwell : Maxwell M (W.fullTest s) := by
  refine maxwell_of_unit_ball (W.seed_band s).lower fun t ht => ?_
  rw [arrow_fullTest _ _ (M.K.log.sub_of_bounded 1 ht).smul_one (W.seed_band s) (W.seed_above s),
    seed_low]
  exact W.steady_bandTest s (M.quasi_q ..) ht

theorem seed_edge {β : ℝ} (hp : 0 < β) (hb : β < 1) {t : ι → ℂ}
    (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 3) ≤ Signs.active (marker M Unit) (W.fullTest s) (seqGerm M.U t) := by
  let g := seqGerm M.U t • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))
  have hg : M.Small g := (M.K.log.sub_of_bounded 1 (ht.mono fun _ => And.right)).smul_one
  have hk : M.N ≤ M.width := fun _ => Nat.le_add_right ..
  let y := push g (W.fullTest s) ⊔ marker M Unit
  have hy : y.Band 0 1 := (band_push g (W.seed_band s)).sup (band_marker ..)
  have ha := (W.arrow_fullTest s hg hy le_sup_right).mp
    ((arrow_push g (W.fullTest s)).weaken le_rfl le_sup_left)
  rw [Signs.active, D_via_sup]
  change _ ≤ y.length - (marker M Unit).length
  refine le_trans ?_ (le_of_eq (length_above_step hk hy le_sup_right))
  refine le_trans ?_ (W.edge_bandTest s (M.quasi_q ..) (hy.lowBits hk) ha ⟨hp.le,hb.le⟩ ht)
  exact algebraMap_mono _ (by linarith)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
