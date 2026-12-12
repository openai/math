module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Small
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.GeneratorVolume
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuedDiagonalization

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Uniform volume approximation

The approximation is uniform at fixed port layout under bounds on the log
singular values and the smallness certificate.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Uniformity`.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

/-- Uniform estimate for the approach to the volume.

The finite-hub expression is at most the volume plus a small error,
uniformly for generators with the same portLayout, bounded log singular values,
and a smallness certificate. The error is on the scale of the smallness
error, portLayout radius, and temperature, times the size allowance.

Cf. MH §B4: the complementary bound, here applied in particular
asymmetrically between two different hub distances. -/
def UniformVolumeBound : Prop :=
  ∀ (m : PortLayout) (X : Type) [Fintype X] [DecidableEq X] (t K : ℝ), 0 < t →
    ∀ᶠ h : ℝ in atTop,
      ∀ (b : ValuedVolumeData), b.t = t →
        ∀ (g : Gen X), g.portLayout = m →
          ∀ s : Spectrum.ValuedSVD g.mat, (∀ i, |s.pitch i| ≤ K) →
            ∀ a d : ℝ, g.Small a d →
              (Fintype.card X : ℝ) * g.feeₚ b h ≤ g.totalₚ b + 100 * d * (a + m.rad + b.t)

end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel.Presentation

/-- Assembly node. -/
class UniformVolumeTheory : Prop where
  uniform [HasFullValueGroup] : OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.UniformVolumeBound

end OAI.NumberTheory.Transcendence.PadicSchanuel
