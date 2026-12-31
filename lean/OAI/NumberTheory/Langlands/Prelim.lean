module

public import OAI.NumberTheory.Langlands.ContactIdeal
public import OAI.NumberTheory.Langlands.Base.Compact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidTotal
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.TimeGroupArtin
public import OAI.NumberTheory.Langlands.GField.Qi

/-!
# Preliminary moment laws

Paper II `fc:O10:moment`, preliminary form for the rigidity argument:
expected contact depths instead of the pointwise formula at infinity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory ArithmeticIntersections Arith TimeGroup

namespace Base

structure Prelim (B : Base) : Prop extends B.CompactLaw where
  intensity (F : GField) : (B.artin F).intensity = artinLambda F
  finite (F : GField) (i : Option Nat.Primes) :
    (B.artin F).FiniteDepth (B.compact i)
  prime_depth (F : GField) (p : Nat.Primes) (e : (B.prime p).Eval) {b} :
    InCone (B.artin F).intensity b →
    (B.artin F).contactDepth e b =
      ∫⁻ z, ENNReal.ofReal (b z) ∂(B.sector p e F).primeLambda
  arch_depth (F : GField) {b} :
    InCone (B.artin F).intensity b →
    (∫⁻ e, (B.artin F).contactDepth e b ∂B.infinity.law) =
      ∫⁻ z, ENNReal.ofReal (b z) ∂archMean F
  arch_total (F : GField) {b} :
    InCone (B.artin F).intensity b →
    B.infinity.total ((B.artin F).contactIdeal b).quot = ∫ z, b z ∂archMean F
  exhausts (F : GField) {b} :
    InCone (B.artin F).intensity b →
    residual B.compact ((B.artin F).contactIdeal b).quot = 0
  /-- Lower tests on the anchor, approaching its mass 1. -/
  normalized (x : ℝ) (hx : x < 1) :
    ∃ b : Profile GField.qi.G, b.ContactTest ∧ x < (∫ z, b z ∂archMean GField.qi) ∧
      ∀ e : B.infinity.Eval, (B.artin GField.qi).contactDepth e b ≤ 1

end Base

class FundamentalCurve.PrelimTheory : Prop where
  prelim (B : Base) [B.Valid] : B.Prelim

namespace Base
export FundamentalCurve.PrelimTheory (prelim)
end Base

end OAI.NumberTheory.Langlands
