module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning
public import OAI.NumberTheory.Langlands.NeutralSeed
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpAPI
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.UniversalTransverse.ScaleLength
import OAI.NumberTheory.Langlands.NeutralSeed.NeutralTransport
import OAI.NumberTheory.Langlands.ModelProperties

/-! # Separation at a horizontal placement

The witness for the MS seed assumption can be transported with absolute
constants unchanged. We give this for coefficient categories receiving
a length-preserving tensor functor from opposite neutrals; in particular,
this applies in the setting of `Morning`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

/-- Absolute separation along tensor functors preserving length. -/
def WaveSeed (c : ℝ) (d : ℕ) : Prop :=
  ∀ (B : Base) [B.Valid] [B.R.NeutralTensor],
    ∀ {M : Ac.{0}} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
    (j : TFun B.R.N.op M), (∀ X, len M (j X) = len B.R.N.op X) →
    ∃ _ : QLinear M, NeutralSeed M c d

open Transverse

theorem exists_waveSeed_of [BaseStrongOpAPI]
    (seeds : ∃ c : ℝ, 0 < c ∧ ∃ d : ℕ, ∀ (B : Base) [B.Valid],
      NeutralSeed B.R.N c d ∧ NeutralSeed B.R.N.op c d) :
    ∃ c, 0 < c ∧ ∃ d, WaveSeed c d := by
  obtain ⟨c, hc, d, s⟩ := seeds
  refine ⟨c, hc, d, ?_⟩
  intro B _ _ M _ _ _ _ j l
  have t : Strong (len B.R.N.op) := BaseStrongOpAPI.strong B
  have := j.qLinear_target
  exact ⟨_, (s B).2.transport (t.universal.scales_of_length l) zero_lt_one⟩

open ArithmeticIntersections Arith Pair.Illum

variable {c : ℝ} {d : ℕ}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [Reamp.{0}]
  {W : Palace S}

theorem WaveSeed.place (h : WaveSeed c d) [W.B.Valid] [Morning W] (P : Pulp W) :
    ∃ _ : QLinear (W.hall.globe P.seat.dress).H,
      NeutralSeed (W.hall.globe P.seat.dress).H c d :=
  h W.B P.seat.dress.m.wire (Morning.dawn P).len

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
