module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.LocalLawDefs

/-!
# Finite word model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Plate

open MeasureTheory Filter Topology

universe u v

variable {X : Type u} [Lattice X] [Ranked X] (S : Shifts X)
  {E : Type v} (F : E → X)

theorem Word.measurable (p : Word E) : Measurable p.read := by
  induction p with
  | flat => exact measurable_pi_apply _
  | shift _ _ h => exact h.add_const _
  | sup _ _ h k => exact h.max k
  | inf _ _ h k => exact h.min k

structure Approx (μ : Measure (E → ℝ)) (p : ℕ → Word E) (f : (E → ℝ) → ℝ) : Prop where
  var : Variable μ f
  bound : ∃ C, ∀ n, ∀ᵐ z ∂μ, |(p n).read z| ≤ C
  lim : ∀ᵐ z ∂μ, Tendsto (fun n => (p n).read z) atTop (𝓝 (f z))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Model (μ : Measure (E → ℝ)) : Prop extends LinearRead μ where
  var (p : Word E) : Variable μ p.read
  calls (p q : Word E) (s : ℝ) :
    gap (S.move (q.eval S F) (-s)) (p.eval S F) =
    ∫ z, max (q.read z - p.read z - s) 0 ∂μ
  dense (f) : Variable μ f → ∃ p, Approx μ p f

theorem LinearRead.zero {μ : Measure (E → ℝ)} (h : LinearRead μ) :
    ∀ᵐ z ∂μ, z 0 = 0 := by
  simpa only [zero_smul, zero_mul] using h.smul 0 0

end OAI.NumberTheory.Langlands.FundamentalCurve.Plate
