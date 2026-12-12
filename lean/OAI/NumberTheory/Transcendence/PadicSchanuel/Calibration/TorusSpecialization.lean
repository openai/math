module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusCoordinates
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ApproximationData

/-!
# Common and arc specializations of torus coordinates

An archimedean place can specialize the packet at the common center or an
arc center. Their relation is given by the arc interpolation polynomials.
The centers agree at the selected finite places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open Filter OAI.NumberTheory.Transcendence.Schanuel.Places

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}

structure Base (P : Packet c z t tc L) where
  t_ne : t ≠ 0
  t_lt : ‖t‖ < 1
  tc_alg : IsAlgebraic ℚ tc
  D : I → ℕ
  D_pos (i) : 0 < D i
  D_coprime (i) : Nat.Coprime p (D i)
  D_log : c.Rate (fun i => Real.log (D i)) (1 - c.a / 2)
  X : I → Coord n → Polynomial ℂ
  coeff_zero (i j) : (X i j).coeff 0 = 1
  eval_tc (i j) : (X i j).eval tc = P.b i j
  paid : ∀ᶠ i in c.U, ∀ a σ, σ ∈ P.bag i a → ∀ j h, ‖σ ((X i j).coeff h)‖ ≤ 1
  budget : ∃ β : I → Place → ℝ, c.Sub (fun i => (P.μ i).toLaw.mean (β i)) ∧
    ∀ᶠ i in c.U, Light (β i) ∧ ∀ v, 0 ≤ β i v ∧
      ∀ j h, v.log ((X i j).coeff h) ≤ h * β i v

variable {P : Packet c z t tc L}

structure Preset (B : Base P) where
  J : I → ℕ
  J_pos (i) : 0 < J i
  J_log : c.Rate (fun i => Real.log (J i)) (8 * c.a)

def Base.arc (B : Base P) (i : I) (σ : Arch) (y : ℂ) (j : Coord n) : ℂ :=
  (B.X i j).eval₂ σ.toAlgHom.toRingHom y

def Preset.torusCenters {B : Base P} (A : Preset B) (i : I) (σ : Arch) (u y : ℂ) :
    TorusCenters n where
  x arc := if arc then B.arc i σ y else σ ∘ P.b i
  t arc := if arc then y else σ tc
  u := u
  J := A.J i
  D := B.D i

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
