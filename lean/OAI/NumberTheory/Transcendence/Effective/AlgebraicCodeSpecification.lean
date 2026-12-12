module

public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import Mathlib.Computability.Partrec

/-!
# Algebraic-number codes

Invalid codes decode to zero. For any code there is a computable normalization
giving an isolating interval and a polynomial for the decoded value.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Effective

/-- Decoder specification, plus algorithm producing actual isolations. -/
structure AlgNormalization : Prop where
  decode (z : AlgCode) (x : ℝ) :
    x = (decodeAlg z : ℝ) ↔
      ((∃! y, z.describes y) → z.describes x) ∧
      (¬(∃! y, z.describes y) → x = 0)
  normalize :
    ∃ f : AlgCode → AlgCode, Computable f ∧
    ∀ z, decodeAlg (f z) = decodeAlg z ∧
      ∀ y : ℝ, (f z).describes y ↔ y = (decodeAlg z : ℝ)

end OAI.NumberTheory.Transcendence.Effective
