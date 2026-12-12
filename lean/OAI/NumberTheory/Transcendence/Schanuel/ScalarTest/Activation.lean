module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Defs

/-!
# Signed scalar witnesses and their properties
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter MovingFlags
open scoped Alphabet

/-- Activation conclusions, assembly node. -/
class ScalarTest.Bounds : Prop where
  fullTest_maxwell {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    Register.Maxwell M (W.fullTest s)
  fullTest_tight {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    FullRegister.Tight (W.fullTest s)
  marker_le_fullTest {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    FullRegister.marker _ _ ≤ W.fullTest s
  fullTest_conj {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    Register.conj (W.fullTest s) = W.fullTest (!s)
  fullTest_length {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    (W.fullTest s).length = (FullRegister.marker M Unit).length + 1
  fullTest_sq {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    (W.fullTest s).sq (FullRegister.marker M Unit) = 1
  fullTest_inf {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) :
    W.fullTest true ⊓ W.fullTest false = FullRegister.marker M Unit

  fullTest_pos {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) :
    Signs.Pos (FullRegister.marker M Unit) (W.fullTest true)
  fullTest_band {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    LimitState.Band 0 1 (W.fullTest s)
  fullTest_edge {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool)
      {β : ℝ} (hp : 0 < β) (hb : β < 1) {t : ι → ℂ}
      (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 3) ≤
      Signs.active (FullRegister.marker M Unit) (W.fullTest s) (seqGerm M.U t)
  fullTest_glint {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    StateFamily.sq (W.fullTest s).rep (W.spark s M.N) = 0
  high_fullTest_glint {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool)
      {L : ι → ℕ} (h : L ≤ M.N) (hk : ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) :
    StateFamily.sq (Register.highBits (L + M.N) (W.fullTest s)).rep (W.spark s L) = 0
  low_fullTest {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M)
      {L : ι → ℕ} (h : L ≤ M.N) (hk : ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) :
    Register.lowBits (M.N - L) (W.fullTest true ⊔ W.fullTest false) = LimitState.anchor _ _ 0

namespace ScalarTest

export ScalarTest.Bounds
  (fullTest_maxwell fullTest_tight marker_le_fullTest fullTest_conj fullTest_length fullTest_sq fullTest_inf
  fullTest_pos fullTest_band fullTest_edge fullTest_glint high_fullTest_glint low_fullTest)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
