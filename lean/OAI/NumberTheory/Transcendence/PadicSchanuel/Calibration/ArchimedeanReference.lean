module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationGrid
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ComplexPoints.LimitEmbeddings
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusSpecialization

/-!
# Reference archimedean torus specializations

Reference centers are attained as ultrafilter limits and satisfy the
estimates used by the finite Fourier comparison.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

open OAI.NumberTheory.Transcendence.Schanuel Filter
variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}

variable [StateSpace.Facts]
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}

/-- ComplexPoints inputs. -/
structure Sprite (A : Preset B) (s : MeasurementStage (P.job d)) where
  σ : s.f.I → Places.Arch
  u : s.f.I → ℂ
  y : s.f.I → ℂ
  easy : ComplexPoints.AvoidsSmallExceptions s.f
  drifts : ComplexPoints.ConvergesAtEmbeddings s.f () (fun m => (Algebra.adjoin ℤ (Set.range (P.b m)) : Set ℂ)) σ
  b_sub (j) : s.clock.Sub (fun i => Real.log ‖σ i (P.b (s.f.n i) j)‖)
  exists_regularSplit : ∀ᶠ i in s.f.V, (A.torusCenters (s.f.n i) (σ i) (u i) (y i)).RegularSplit (s.clock.k i) s.clock.a s.s
  y_norm : ∀ᶠ i in s.f.V, ‖y i‖ = Real.exp (Real.log ‖t‖ * s.clock.k i ^ s.clock.a)

abbrev Sprite.torusCenters {A : Preset B} {s : MeasurementStage (P.job d)}
    (F : Sprite A s) (i : s.f.I) : TorusCenters n :=
  A.torusCenters (s.f.n i) (F.σ i) (F.u i) (F.y i)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
