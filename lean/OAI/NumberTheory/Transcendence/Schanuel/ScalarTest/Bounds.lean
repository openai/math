module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Activation
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Lifting
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Positivity
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Amplification
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Lifting
import OAI.NumberTheory.Transcendence.Schanuel.Signs.Diamond
import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSteps
import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Endpoints
import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Metric
import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.HighBits
import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Permutation

/-!
# The activations, assembled
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open ScalarTest

theorem ScalarTest.Bounds.of_estimates [DigitScale.Facts] [DigitPhase.DecodingBounds] [MatrixAction.LocalBound] : ScalarTest.Bounds where
  fullTest_maxwell W s := W.seed_maxwell s
  fullTest_tight W s := W.fenced s
  marker_le_fullTest W s := W.seed_above s
  fullTest_conj W s := W.day_conj s (broad_N _)
  fullTest_length W s := W.day_length s (broad_N _)
  fullTest_sq W s := W.day_sq s (broad_N _)
  fullTest_inf W := W.day_inf (broad_N _)
  fullTest_band W s := W.seed_band s
  fullTest_edge W s := W.seed_edge s
  fullTest_glint W s := W.day_glint s (broad_N _)
  high_fullTest_glint {_} {M} _ W s L h hL := by
    change (Register.highBits (L + M.N) (W.day s M.N)).rep.sq _ = _
    rw [W.sunrise s h (broad hL)]
    exact W.day_glint s (broad hL)
  low_fullTest W _ h hL := W.low_dark h (broad hL)
  fullTest_pos {ι} {M} _ W := by
    intro f hd hb
    have hx := FullRegister.band_marker M Unit
    have hy := W.seed_band true
    apply W.rosy hd hb
    · exact Signs.clouded_graph hx hy f fun i => (hd i).continuousOn_ball
    · intro z; rw [Signs.length_graph hx hy (Signs.small_slope M hb z), Register.length_pair]
    · intro z
      rw [← FullRegister.pair_marker]
      exact (Signs.graph_between hx hy (FullRegister.maxwell_marker M Unit) (W.seed_maxwell true)
        (W.seed_above true) (Signs.small_slope M hb z)).1

theorem ScalarTest.Lift.of_estimates [Microstates.Seed] [ScalarTest.Bounds] [DigitPhase.DecodingBounds] (h : PhaseTest.PhaseAttainment) :
    ScalarTest.Lift where
  fullTest_liftable W s := by
    have hs := W.fullTest_glint s
    rw [spark_eq_run] at hs
    exact FullRegister.liftable_of_low (W.fullTest_band s) _ (W.rawTest_caps s _) hs (W.unitary_disp h s)

end OAI.NumberTheory.Transcendence.Schanuel
