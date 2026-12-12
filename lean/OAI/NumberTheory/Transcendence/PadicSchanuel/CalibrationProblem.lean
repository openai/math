module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.IntegralScale
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.SplitMeans
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Scales

/-!
# Data for two-place calibration

Fix a growth scale, product-formula laws, and a finite family of subsets
with a lower bound on their p-adic mass. The archimedean calibration has
one slot and uses parameter `η = 16 * a`, so its slack is `a`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open Filter OAI.NumberTheory.Transcendence.Schanuel

structure CalibrationProblem (p : ℕ) [Fact p.Prime] where
  d : IntegralScale
  μ : ℕ → ProductFormula.Law p
  P : Type
  [finiteP : Finite P]
  packet : ℕ → P → Set (ProductFormula.PadicAlgEquiv p)
  mass : ∀ᶠ n in d.U, ∀ s, d.clock.k n ^ (1000 * d.a - 1) ≤ (μ n).mass (packet n s)

attribute [instance] CalibrationProblem.finiteP

namespace CalibrationProblem

variable {p : ℕ} [Fact p.Prime] (j : CalibrationProblem p)

abbrev plan : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan where
  U := j.d.U
  k := j.d.k
  k_large := j.d.k_large
  k_grows := j.d.grows
  η := 16 * j.d.a
  margin := by
    constructor
    · exact mul_pos (by norm_num) j.d.a_pos
    · linarith only [j.d.a_lt]
  μ n := (j.μ n).toLaw
  P := Unit
  packet _ _ := Set.univ
  mass n _ := by
    rw [Places.Law.mass_univ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (j.d.clock.one_lt_k n).le
      (by linarith only [j.d.a_lt])

lemma plan_a : j.plan.a = j.d.a := by
  unfold OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.a
  change 16 * _ / 16 = _
  ring

lemma plan_h (n : ℕ) : j.plan.h n = j.d.clock.k n ^ j.d.a := by
  rw [OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.h, plan_a]
  rfl

abbrev waist (s : ℝ) (hs : s ∈ j.d.clock.interval) : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Waist j.plan where
  β := s
  lower := by
    rw [plan_a]
    have hl : 1 - j.d.a / 4 ≤ s := hs.1
    linarith only [hl, j.d.a_pos]
  upper := by
    have hu : s ≤ 1 - j.d.a / 8 := hs.2
    linarith only [hu, j.d.a_pos]

end CalibrationProblem
end OAI.NumberTheory.Transcendence.PadicSchanuel
