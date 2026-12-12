module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Carry
public import OAI.Analysis.NegligibleDistance
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LocalBound
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Grading

/-!
# Macroscopic phase tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable {X : ι → Type} [∀ i, Alphabet (X i)]

theorem negligible_const (M : DigitScale ι) (c : ℝ) : M.Negligible fun _ => c :=
  M.eval_const (c ^ 2)

/-- Passing a query family. -/
def Wave (W : ScalarTest M) (x : StateFamily M.toScaledFamily X) (z : ∀ i, X i → ℂ) : Prop :=
  M.Negligible fun i => (W.actionFamily i).pay (x i) (z i)

variable {W : ScalarTest M}
variable {x : StateFamily M.toScaledFamily X} {z w : ∀ i, X i → ℂ}

theorem Wave.negligible (h : W.Wave x z) :
    M.Negligible fun i => (W.actionFamily i).pay (x i) (z i) := h

theorem wave {b : ι → ℝ} (hb : M.Negligible b)
    (h : ∀ᶠ i in M.U, (W.actionFamily i).pay (x i) (z i) ≤ b i) : W.Wave x z :=
  hb.mono (fun _ => MatrixAction.pay_nonneg ..) h

theorem Wave.add (hz : W.Wave x z) (hw : W.Wave x w) : W.Wave x (z + w) :=
  wave (hz.negligible.add hw.negligible) (.of_forall fun _ => MatrixAction.pay_add ..)

theorem Wave.sub (hz : W.Wave x z) (hw : W.Wave x w) : W.Wave x (z - w) :=
  wave (hz.negligible.add hw.negligible) (.of_forall fun _ => MatrixAction.pay_sub ..)

theorem wave_equiv (h : W.Wave x (z - w)) : W.Wave x z ↔ W.Wave x w :=
  ⟨fun hz => sub_sub_cancel z w ▸ hz.sub h,
   fun hw => sub_add_cancel z w ▸ h.add hw⟩

theorem Wave.smul (hz : W.Wave x z) {t : ι → ℂ} (B : ℝ)
    (ht : ∀ᶠ i in M.U, ‖t i‖ ≤ B) : W.Wave x (fun i => t i • z i) :=
  wave (hz.negligible.const_mul ⌈B⌉₊) (ht.mono fun _ h =>
    MatrixAction.pay_smul _ _ _ _ (h.trans (Nat.le_ceil _)))

theorem Wave.neg (hz : W.Wave x z) : W.Wave x (-z) :=
  hz.negligible.congr (.of_forall fun _ => (MatrixAction.pay_neg ..).symm)

theorem Wave.congr (hz : W.Wave x z) (h : ∀ᶠ i in M.U, ∀ a, z i a = w i a) : W.Wave x w :=
  hz.negligible.congr (h.mono fun _ e => congrArg _ (funext e))

variable (W)
variable [∀ i, AddCommGroup (X i)]

theorem wave_carry (hx : StateFamily.Caps 0 1 x) (B : ℝ)
    (hz : ∀ᶠ i in M.U, ∀ a, z i a ∈ Arith.gaussian ∧ ‖z i a‖ ≤ B) :
    W.Wave x z := by
  apply wave (negligible_const M (MatrixAction.carryPrice B))
  filter_upwards [hx,hz] with i hi hz
  exact MatrixAction.pay_carry _ hi.lower (fun a => (hz a).1) (fun a => (hz a).2)

variable [MatrixAction.LocalBound]

theorem wave_tiny (hx : StateFamily.Caps 0 1 x)
    (hz : ∀ᶠ i in M.U, ∀ a, ‖z i a‖ ≤ Real.exp (-4*M.k i)) :
    W.Wave x z := by
  apply wave (negligible_const M (MatrixAction.diskBound W.C))
  filter_upwards [hx,hz] with i hi hz
  exact MatrixAction.pay_le _ fun hw => MatrixAction.LocalBound.tiny_fee _
    (by norm_num) (by norm_num) (StateSpace.Lower.switchable hi.lower) hw hz

theorem wave_tiny_carry (hx : StateFamily.Caps 0 1 x) (B : ℝ)
    (hz : ∀ᶠ i in M.U, ∀ a, ‖z i a‖ ≤ B ∧
      ∃ d ∈ Arith.gaussian, ‖z i a - d‖ ≤ Real.exp (-4*M.k i)) :
    W.Wave x z := by
  let d := fun i a => Classical.epsilon fun d =>
    d ∈ Arith.gaussian ∧ ‖z i a - d‖ ≤ Real.exp (-4*M.k i)
  apply (wave_equiv (W.wave_tiny (z := z-d) hx (hz.mono fun _ h a =>
    (Classical.epsilon_spec (h a).2).2))).mpr
  apply W.wave_carry hx (B + 1)
  filter_upwards [hz] with i hi a
  have h : d i a ∈ Arith.gaussian ∧ ‖z i a - d i a‖ ≤ Real.exp (-4*M.k i) :=
    Classical.epsilon_spec (hi a).2
  refine ⟨h.1, ?_⟩
  rw [← sub_sub_cancel (z i a) (d i a)]
  exact (norm_sub_le ..).trans (add_le_add (hi a).1 (h.2.trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (M.k_pos i).le))))

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
