module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs

/-!
# Vanishing of diffusion

The statement of Paper II `fc:contact:diffusion`.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections _root_.MeasureTheory

/-- For every level the wave exists, has zero diffusion, and is given off
the identity by its jump measure on symmetric tests vanishing there. -/
structure LieDiffusionVanishing : Prop where
  level {R : Arith} [Arith.Ambient R] {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion P G}
    (h : m.IsLevel) :
    IsLieWave m.retainedᶜ m.law (lieWave m.retainedᶜ m.law) ∧
    ∀ W, IsLieWave m.retainedᶜ m.law W →
      W.PureJump ∧ (∀ l, W.A l = 0) ∧
      ∀ f : TimeGroup G → ℂ, IsGroupTest f → (∀ z, f z⁻¹ = f z) → f 1 = 0 →
        Integrable f W.Ω ∧ W.L f = ∫ z, f z ∂W.Ω

