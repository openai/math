module

public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.ArithmeticGeometry.Langlands.Codec.Digits

/-!
# The recurrence speaker

A version after preparing coefficients, rows and columns over a common local field.
Power growth everywhere; sharp exponent hypothesis at one embedding.
See thm:R.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open ArithmeticGeometry.Langlands

set_option autoImplicit false

open Filter _root_.NumberField Polynomial

structure Sharp (w : FinPlace ℚ → ℝ) (β : ℝ) : Prop where
  upper (b : ℝ) : β < b → ∀ᶠ v in cofinite, w v ≤ (v.q : ℝ) ^ b
  lower (b : ℝ) : b < β → ∃ᶠ T in atTop,
    Real.exp (b * T) < (PNT.ideals ℚ).mass w (Set.Icc T (T + 1))

def Speaker : Prop :=
  ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (R : Rows (AbsGal ℚ) K), R.rep.FinitelyRamified →
    ∀ {E : Type} [Field E] [NumberField E] [Normal ℚ E]
      (c : Codec E K) (t : FinPlace ℚ → 𝓞 E) (σ : E →+* ℂ) (β : ℝ),
      (∃ h : ℝ, ∀ᶠ v in cofinite, ∀ τ : E →+* ℂ, ‖τ (t v)‖ ≤ (v.q : ℝ) ^ h) →
      Sharp (fun v => ‖σ (t v)‖ ^ 2) β →
      (∃ d : K, ‖d‖ ≤ 1 ∧ ∀ᶠ v in cofinite, c.emb (t v) = d * R.coeff v.aFrob) →
      ∀ v : FinPlace ℚ, R.rep.UnramifiedAt v →
        ∀ Q : Polynomial ℤ, Q.Monic → aeval (R.act v.aFrob) Q = 0 →
          ∃ z z' : ℂ, aeval z Q = 0 ∧ aeval z' Q = 0 ∧ z * z' = ((v.q : ℝ) ^ β : ℝ)

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
