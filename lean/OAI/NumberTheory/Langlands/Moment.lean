module

public import OAI.NumberTheory.Langlands.Prelim
public import OAI.NumberTheory.Langlands.Conj
public import OAI.NumberTheory.Langlands.BraidAnchor

/-!
# Moment and exhaustion

Target Paper II `fc:O10:moment`. Positive integrable functions are represented
nonnegative everywhere; ideal map respects a.e. by the contact ideal law.

The compact place and eval binders are `i : Option Nat.Primes`, `e : (B.compact i).Eval`.
Sector at infinity is the conjugation choice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory TimeGroup
open scoped ENNReal

namespace Base

/-- The contact measure at an individual evaluation, `λ_{v,ω}`. -/
def kernelMeasure (B : Base) (F : GField) :
    (i : Option Nat.Primes) → (B.compact i).Eval → Measure (TimeGroup F.G)
  | some p, e => (B.sector p e F).primeLambda
  | none, e => archLambda (B.conj F e)

structure MomentLaw (B : Base) : Prop extends B.Prelim, B.ConjLaw where
  depth (F : GField) i (e : (B.compact i).Eval) {b} :
    InCone (B.artin F).intensity b →
      (B.artin F).contactDepth e b = ∫⁻ z, ENNReal.ofReal (b z) ∂B.kernelMeasure F i e
  integrable (F : GField) i (e : (B.compact i).Eval) {b : TimeGroup F.G → ℝ} :
    Integrable b (B.artin F).intensity → Integrable b (B.kernelMeasure F i e)
  distance (F : GField) {a b} :
    InCone (B.artin F).intensity a → InCone (B.artin F).intensity b →
      edist ((B.artin F).contactIdeal a) ((B.artin F).contactIdeal b) =
        ∑' i, ∫⁻ e, ENNReal.ofReal
          |∫ z, a z - b z ∂B.kernelMeasure F i e| ∂(B.compact i).law
  anchored : B.Anchored B.infinity
  /-- Independence: every anchoring test defines the same shifts —
  even with weaker regularity and positivity on its non-prime part. -/
  qi {b} :
    InCone (B.artin GField.qi).intensity b →
    (∀ z, z.1.toAdd ∈ primeTimes → b z = 0) →
      ((B.artin GField.qi).contactIdeal b).form =
        B.infinity.path (-(∫ z, b z ∂(B.artin GField.qi).intensity))

end Base

class FundamentalCurve.MomentTheory : Prop where
  momentLaw (B : Base) [B.Valid] : B.MomentLaw

namespace Base
export FundamentalCurve.MomentTheory (momentLaw)
end Base
end OAI.NumberTheory.Langlands
