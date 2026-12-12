module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.MeanEstimate
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.PadicPhases


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Puiseux PeriodBounds ExactCosts PriceSelection MeasureTheory Arith
open scoped EmbeddingLaw OAI.Analysis.Harmonic

attribute [local instance] primes_fact

section

variable {J : Type} [PadicSchanuel.LocalWeights.HasFullValueGroup] {p : ℕ} [Fact p.Prime]

def PriceSelection.Fountain.swirl (g : Fountain p) (i : J → ℕ)
    (w : J → ℕ+) (x : J → ℂ_[p]) (j : J) : SpreadDescent :=
  glaze g.deluge.lift (x j) *
    (WithAbs.equiv _).symm (g.phase (i j)) ^ (w j : ℕ)

end

namespace Test

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K F : Type} [Field K] [Field F]
variable (T : Test M Y Q C J K)
variable [Fintype Q] [Fintype C] [Nonempty C] [Fintype J]

def ice (i : K →+* F) [PadicSchanuel.LocalWeights.HasFullValueGroup] (p : Nat.Primes) (L : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.LocalPriceExtension p.val)
    (arg : J → SpreadDescent) (w : C → ℂ) {t : ℝ} (z : Slip F p t) : ℝ :=
  T.vol (.frozen .full L (z.1.comp i) arg) w (L.up z.2)

end Test

end OAI.NumberTheory.Transcendence.VolumeComparison
