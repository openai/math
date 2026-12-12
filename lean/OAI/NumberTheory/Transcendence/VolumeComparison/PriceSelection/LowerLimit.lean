module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ThermalParameters
public import OAI.NumberTheory.Transcendence.VolumeComparison.JointSampling.JointLaw

/-!
# Choosing the bottom limit

Wick: freedom of the bottom limit for a fixed cloud filter in *Arithmetic estimates* §H, §13.
See LocalFamily. Reuses JointSampling clock;
similar freedom to JointSampling TX for *p-adic Schanuel*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open PeriodBounds Filter OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.Schanuel.Presentation

/-- Arbitrary UL going to infinity; cloud-size UL given separately. -/
structure Wick (k : ℝ) (U : Ultrafilter ℕ) where
  free : U.toFilter ≤ atTop
  one_le : 1 ≤ k
  J : Type
  u : Ultrafilter J
  M : J → ℝ
  tendsto : Tendsto M u atTop

namespace Wick

variable {k : ℝ} {U : Ultrafilter ℕ}

abbrev simple (hk : 1 ≤ k) (hU : U.toFilter ≤ atTop) : Wick k U :=
  ⟨hU, hk, ℕ, U, Nat.cast, tendsto_natCast_atTop_atTop.mono_left hU⟩

variable (w : Wick k U) (oil : ∀ b, Thermal (tick b))

abbrev atSide (side : ℕ → Side) : ThermalInput where
  ι := ℕ
  b := JointSampling.dayBurn U w.free
  side := side
  price := oil
  B := Nat.succ
  b_pos := Nat.succ_pos
  step _ := rfl
  k := k
  k_one := w.one_le
  J := w.J
  u := w.u
  M := w.M
  tendsto := w.tendsto
  lower := (JointSampling.dayBurn U w.free).bounded

abbrev fuel : ThermalInput := w.atSide oil fun _ => .east

end Wick

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
