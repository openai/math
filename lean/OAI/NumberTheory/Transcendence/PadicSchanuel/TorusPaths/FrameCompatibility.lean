module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.PermutationRepresentations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TorusFrames

/-!
# Comparison with Fourier frame transport

A family of step transports agrees with the Fourier frame change if their
matrices agree at the masked logarithms of the source and target markings.
For each allowed step the equality holds eventually in both sampling
ultrafilters.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths
open OAI.NumberTheory.Transcendence.Schanuel Filter
open OAI.NumberTheory.Transcendence.Schanuel.Calibration (cloud)

variable {p L : ℕ} [Fact p.Prime] [Fact L.Prime] [StateSpace.Facts] {j : CalibrationProblem p}
  {s : MeasurementStage j}
variable {sh : Polylogarithm.Shape} {v : PermutationRepresentation s L sh} {w : WidthProfile}

def TransportFamily.MatchesFrames (g : TransportFamily v w)
    (V W : sh.Q) (code : ℕ → PathStep sh.Q → sh.Code)
    (logs : Bool → s.f.I → ℕ → sh.Q → ℂ) : Prop :=
  ∀ arc e, PathStep.Allowed arc e → ∀ᶠ i in s.f.V, ∀ᶠ b in cloud,
    evalGL b (g.leg arc i e) =
      FourierFrames.torusTransport (code (s.f.n i) e) (e.dir V W)
        (w.width (s.f.n i) b) (v.act (s.f.n i) b)
        (mask (e.src V) (logs arc i b)) (mask (e.dst V W) (logs arc i b))

end OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths
