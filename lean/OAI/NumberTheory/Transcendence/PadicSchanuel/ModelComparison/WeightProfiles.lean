module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.TwoStageEncoding
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.ArchimedeanReference
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.CoincidentFrames

/-!
# Weight profiles of polylogarithmic flags

Use the grades of input and output coordinates as filtration indices. Amplify the base
weight and shift the output weights to account for nonlinear coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Matrix

variable (s : Shape) (E : ℕ)

/-- Base weight schedule. -/
def weight : s.Wire → ℕ :=
  Sum.elim (fun j => E + 10 * s.grade (.inl j)) (fun i => 10 * s.grade (.inr i))

@[simp] lemma weight_inl (j) : s.weight E (.inl j) = E + 10 * s.grade (.inl j) := rfl
@[simp] lemma weight_inr (i) : s.weight E (.inr i) = 10 * s.grade (.inr i) := rfl

lemma weight_le (i) : s.weight E i ≤ E + 10 * s.R := by
  have := s.grade_le i
  rcases i with j|i
  · rw [weight_inl]
    omega
  · rw [weight_inr]
    omega

lemma grade_le_weight (i) : s.grade i ≤ s.weight E i := by
  rcases i with j|i
  · rw [weight_inl]
    omega
  · rw [weight_inr]
    omega

variable {ι : Type*}

abbrev lens {u : Ultrafilter ι} (basis : GL s.Wire (UltraGerm u ℂ)) : Profile u s.Wire :=
  MovingFlags.coincidentProfile (s.weight E) s.grade basis

abbrev series (u : Ultrafilter ι) (basis : ι → GL s.Wire ℂ) :=
  s.lens E (linearGerm u basis)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.TwoStageEncoding
open OAI.NumberTheory.Transcendence.Schanuel Calibration

variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}

variable [StateSpace.Facts] {d' : ℕ} {s : MeasurementStage (P.job d')} (g : TwoStageEncoding B d)

/-- Flag matrix at the nominal final setting (arc uses full tapes
and both switches; common uses prefix and first switch only). -/
abbrev nominal (F : Sprite g.preset s) (arc : Bool) (i : s.f.I) :=
  d.shape.flag (g.code (s.f.n i) arc) ((F.torusCenters i).ℓ arc true arc)

/-- Profile at one of the two ends, in geometric markings. -/
abbrev profile (E : ℕ) (F : Sprite g.preset s) (arc : Bool) :=
  d.shape.series E s.f.V (g.nominal F arc)

end OAI.NumberTheory.Transcendence.PadicSchanuel.TwoStageEncoding
