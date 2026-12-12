module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MatrixIdentities

/-!
# Theta block estimates

Further bounds at the individual block level.
-/

@[expose] public section
noncomputable section

open scoped UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

structure ThetaBlockBounds : Prop where
  block_unit (l : Level) (b w f τ p) : IsUnit (l.block w τ (l.coord b f) p)
  block_holo (l : Level) (b w f p σ j) (τ : ℍ) :
    DifferentiableAt ℂ
      (fun z => l.block w (UpperHalfPlane.ofComplex z) (l.coord b f) p σ j) τ
  half_small (l : Level) (p) : ‖l.half.val p‖ ≤ 1

  /-- Log estimates also for the theta values themselves; positive
  log growth not uniform in the lift so also take a lift bound B. -/
  block_log {K : Set ℍ} (hK : IsCompact K) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ τ ∈ K, ∀ (l : Level) (b w f p),
      let v := l.coord b f
      let F := l.toll C b f p
      0 ≤ F ∧
      theta τ (Z τ v) ≠ 0 ∧
      |Real.log ‖theta τ (Z τ v)‖| ≤ F ∧
      |Real.log ‖theta τ (2 * Z τ v)‖| ≤ F ∧
      (p ≠ 0 →
        let L := Real.log ‖theta τ (2 * Z τ ((w : l.Half).val p))‖
        (-L) ≤ F ∧ (‖w.val p‖ ≤ B → |L| ≤ F))

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
