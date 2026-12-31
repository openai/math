module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Modification
public import OAI.NumberTheory.Langlands.EulerData.LocalFactor

/-!
# Analytic upper bound: interface

Paper 6, `inv:reflection`, `inv:mellin` through scalar Plancherel.

The argument is applied for a pure spectral vector. We have a small number of
original Euler products (`D i`) with corresponding modified products (`E i`).
On the integral side, at each place there is a local zeta integral (`Z v`) and
a dual integral (`Z' v`). These obey a functional equation with multiplier given,
up to a sign/phase, by a product of shifted gamma factors attached to the original
data. Zeta integrals agree with L-factors at almost all places. The global scalar
coefficient and its dual (`f`, `f'`) have Laplace transforms built from these local
integrals, by unfolding.

The conclusion is a weighted energy inequality comparing the forward and dual
coefficients. Its constant is *uniform*, for all such data meeting the same basic
bounds (`B`). In particular it is independent of the spectral constituent.

We work with logarithmic determinant-norm variable `x`. Laplace variables are
not centered. We use the convention `exp(s*x)`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

variable {F : Type} [Field F] [NumberField F]

/-- Energy with weight `exp(r*x)`. -/
def energy (f : ℝ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (r * x))

/-- Laplace transform given by local meromorphic factors, for real part
sufficiently large. Stated assuming existence of the product; this will be
automatic from the other hypotheses. -/
structure IsUnfolded (f : ℝ → ℂ) (c : ℂ) (Z : Place F → Mer) : Prop where
  continuous : Continuous f
  unfolds :
    ∀ᶠ s in comap Complex.re atTop,
      ∀ l : ℂ, HasProd (fun v => Z v s) l →
        Integrable (fun x => f x * Complex.exp (s * x)) ∧
        (∫ x, f x * Complex.exp (s * x)) = c * l

/-- Relation tying the prescribed epsilon and gamma factors to local L-factors. -/
structure EpsilonLaw (D : EulerData F) (γ ε : Place F → MerUnits) : Prop where
  gamma (v) :
    γ v = ε v * (D.bar.localFactor v).reflect 1 / D.localFactor v
  norm (v) : ∃ C : ℝ, 0 < C ∧ ∀ s, ‖ε v s‖ = C ^ ((1 : ℝ) / 2 - s.re)
  cofinite : ∀ᶠ v in cofinite, ε v = 1
  total (s) : (∏ᶠ v, ‖ε v s‖) = D.conductor ^ ((1 : ℝ) / 2 - s.re)

/-- Euler-root conditions on the original products at distinguished places. -/
def OnCircle (S : Finset (FinPlace F)) (D : EulerData F) : Prop :=
  ∀ v ∈ S, ∀ α ∈ D.roots v, ‖α‖ = 1

/-- Holomorphic on the indicated region, vertical polynomial growth there. -/
structure On (s : Set ℝ) (f : Mer) : Prop where
  reg (z : ℂ) (hz : z.re ∈ s) : f ∈ Mer.Reg z
  poly (a b : ℝ) : f.IsVerticalPolyOn (s ∩ Set.Icc a b)

variable {ι : Type} [Fintype ι]

/-- Data for local integrals, suppressing here that they are integrals. -/
structure LocalLaws (S : Finset (FinPlace F)) (D : ι → EulerData F)
    (t : ι → ℝ) (γ : ι → Place F → MerUnits) (Z Z' : Place F → Mer)
    (η : Place F → ℂ) : Prop where
  right (v) : On (Set.Ici (1 / 2)) (Z v)
  dual (v) : On (Set.Ici (1 / 2)) (Z' v)
  stronger (v) (hv : v ∈ S) : On Set.univ (Z (.finite v))
  fe (v) :
    (Z' v).reflect 1 =
      Mer.const (η v) * (↑(∏ i, (γ i v).translate (t i)) : Mer) * Z v
  phase (v) : ‖η v‖ = 1
  good : ∀ᶠ v in cofinite,
    η v = 1 ∧ Z v = (↑(∏ i, ((D i).localFactor v).translate (t i)) : Mer)

/-- Uniform energy bound when there are no poles. -/
def AnalyticUpper : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinPlace F)) (n B : ℕ),
  ∀ᶠ b : ℝ in atTop,
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {ι : Type} [Fintype ι]
      (D E : ι → EulerData F) (t : ι → ℝ) (γ ε : ι → Place F → MerUnits)
      (Z Z' : Place F → Mer) (η : Place F → ℂ) (c : ℂ) (f f' : ℝ → ℂ),
      Fintype.card ι ≤ n →
      (∀ i, |t i| < 1 / 2) →
      (∀ i, OnCircle S (D i)) →
      (∀ i, IsModification S B (D i) (E i)) →
      (∀ i, ¬ HasPole (E i)) →
      (∀ i, EpsilonLaw (D i) (γ i) (ε i)) →
      LocalLaws S D t γ Z Z' η →
      IsUnfolded f c Z →
      IsUnfolded f' c Z' →
      energy f (1 - 2 * b) ≤ C * energy f' (1 + 2 * b)

end

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
