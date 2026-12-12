module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Innovation

/-!
# Window costs

*Arithmetic estimates* §12 motivation inequalities. The two scalar expenses scale
respectively as t N S and (at most) C' t m k for a window.
Use the log-operator charge for a diagonal; also relate to the
actual cloud displacement upon rescaling copies of any common
point, at any stage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice Circuit Filter Topology Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι : Type} [OperatorBounds] {F : Pod ι}

/-- Powers in the disk coordinate: downward shift D. -/
structure Downward (F : Pod ι) (z : ι → ℂ) (p : ι → ℕ) (u D : ℝ) : Prop where
  charge i : F.b.t i * Real.log ‖z i ^ p i‖ = -(F.b.t i * p i * u)
  limit : Tendsto (fun i => F.b.t i * p i * u) F.b.U (𝓝 D)
  shifts (X : Safe F.C.mood) (x : Hall F.C X) :
    Pushes x.toCell (shift x (-D)).toCell (fun i => z i ^ p i • 1)

def localDiag (m : ℕ) (z : ℂ) :=
  diagonal (fun j : Fin m => z ^ j.val)

/-- Weight change on the local window. -/
structure Reweight (F : Pod ι) (w : Board ι) (z : ι → ℂ) (v D : ℝ) : Prop where
  limit : Tendsto (fun i => F.b.t i * w.m i * v) F.b.U (𝓝 D)
  expense (i) :
    let A := localDiag (w.m i) (z i)⁻¹
    let B := localDiag (w.m i) (z i)
    A * B = 1 ∧ B * A = 1 ∧
    ‖A‖ ≤ Real.exp (w.m i * v) ∧ ‖B‖ ≤ 1
  stage (X : Safe F.C.mood) :
    ∃ f : Hall F.C (w.Rack F ◇ X) → Hall F.C (w.Rack F ◇ X),
      Isometry f ∧
      (∀ x, Pushes x.toCell (f x).toCell (fun i => localDiag (w.m i) (z i)⁻¹ ⊗ₖ 1)) ∧
      (∀ x, |vol (f x) - vol x| ≤ D) ∧
      ∀ y : Hall F.C X, Strip (f (hallO _ _ ⊠ y)) (hallO _ _ ⊠ y) D

def Caliper : Prop :=
  ∀ {ι : Type} [OperatorBounds] (F : Pod ι) (w : Board ι)
    (k S R H θ : ℝ),
    0 < k → 0 < S → 0 < R → 0 < H → 0 < θ →
    w.Fits k S R H θ F.b.U F.b.t →
    -- Width fractions
    Tendsto (fun i => 1 / (w.N i : ℝ)) F.b.U (𝓝 0) ∧
    (∀ i, (w.m i : ℝ) / w.N i = 1 / w.P) ∧ 0 < 1 / (w.P : ℝ) ∧
    -- Wrap scale
    (∀ (z : ι → ℂ) (p : ι → ℕ) (u a b : ℝ), 0 ≤ a → a ≤ b →
      0 ≤ u → (∀ i, ‖z i‖ = Real.exp (-u)) →
      (∀ᶠ i in F.b.U, a * w.N i ≤ p i ∧ (p i : ℝ) ≤ b * w.N i) →
      ∃ D, a * H * R * (u / S) ≤ D ∧ D ≤ 2*b*H*R*(u / S) ∧ Downward F z p u D) ∧
    -- Window scale
    ∀ (z : ι → ℂ) (v C : ℝ), 0 ≤ v → v ≤ C*k → (∀ i, ‖z i‖ = Real.exp (-v)) →
      ∃ D, 0 ≤ D ∧ D ≤ 2 * C * θ * R ∧ Reweight F w z v D

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
