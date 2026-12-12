module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Column

/-!
# Scalar arrow decoder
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

open MovingFlags DigitPhase

local notation "spot" => W.bandTest s M.N

variable [StateSpace.Facts] [MatrixAction.LocalBound] [DecodingBounds] {t : ι → ℂ}

local notation "torch" => seqGerm M.U t • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))

private theorem lamp_iff (hq : M.QuasiAdditive (q M.N torch))
    {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (M.N i) Unit)} {a}
    (hc : x.Caps 0 1) (hx : x.Represents a) (ht : ∀ᶠ i in M.U, ‖t i‖ ≤ 1) :
    Arrow torch spot a ↔ W.Wave x (fun i y => twist s (t i) * color s (y ())) := by
  rw [← matrixGerm_one, ← matrixGerm_smul] at hq ⊢
  rw [W.arrow_bandTest s hc hx (B := 1) _ hq]
  · simp only [Fintype.sum_unique, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  · exact ht.mono fun i hi => by simpa

theorem steady_bandTest (hq : M.QuasiAdditive (q M.N torch)) (ht : ∀ᶠ i in M.U, ‖t i‖ ≤ 1) :
    Arrow torch spot spot := by
  obtain ⟨x,hx,hc⟩ := (W.bandTest_band s (broad_N M)).exists_rep
  rw [W.lamp_iff s hq hc hx ht]
  exact ((W.bandTest_le s (broad_N M) hc hx).mp le_rfl).smul (t := fun i => twist s (t i)) 1
    (by simpa only [norm_twist])

theorem edge_bandTest (hq : M.QuasiAdditive (q M.N torch))
    {a : Register M.toScaledFamily M.N Unit} (ha : a.Band 0 1) (h : Arrow torch spot a)
    {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 2) ≤ a.length := by
  obtain ⟨x,hx,hc⟩ := ha.exists_rep
  rw [← hx.length_eq]
  rw [W.lamp_iff s hq hc hx (ht.mono fun _ => And.right)] at h
  exact W.edge_length_bus s (broad_N M) hc hb (by simpa only [norm_twist]) h

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
