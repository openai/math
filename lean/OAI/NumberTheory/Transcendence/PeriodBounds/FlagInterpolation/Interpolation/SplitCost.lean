module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Schwarz
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MovingFrames


namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]

public theorem left_eq_flat (g : Gauge n) (z v : ℂ) :
    Vec.left (fun x => (g x).val) z v = flat g z v := by
  rw [flat, Matrix.GeneralLinearGroup.coe_inv]
  rfl

public theorem Split.quiet [Digit] {A : Arena} {t : Therm}
    {g : Gauge n} {p : n → ℤ} {z : ℂ}
    (hs : Split p g z) (W : ℤ → ComplexState A t Unit) (v : ℂ) :
    Vec.Quiet (W ∘ p) (head p g z v) := by
  refine ⟨hs.skew v, fun i j hij => congrArg W ?_⟩
  by_contra h; exact hij (shiftHomog_shiftPart (by omega))

public theorem Split.flex [Digit] {A : Arena} {t : Therm}
    {P : PairGauge} {g : Gauge n} {p : n → ℤ} {z : ℂ}
    (hs : Split p g z) (W : ℤ → ComplexState A t Unit)
    {L r : ℝ} (hl : ‖theta p g z 1‖ ≤ L)
    (hr : ∀ i j, p j = p i + 1 → P.H (W (p i)) (W (p j)) ≤ r) :
    Vec.Flex P (W ∘ p) L r (Vec.left (fun x => (g x).val) z) := by
  refine ⟨theta p g z 1, fun i => shiftHomog_shiftPart (by omega), hl, fun i j hij => hr i j ?_,
    fun v => ⟨_, hs.quiet W v, ?_⟩⟩
  · by_contra h; exact hij (shiftHomog_shiftPart (by omega))
  rw [left_eq_flat, hs.decomp, psi, hs.hol v]

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
