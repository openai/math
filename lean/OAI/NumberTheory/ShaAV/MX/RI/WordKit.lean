module
public import OAI.NumberTheory.ShaAV.Line.Standard
public import OAI.NumberTheory.ShaAV.MX.RI.HasRI
public import OAI.NumberTheory.ShaAV.MX.RI.Short
public import OAI.NumberTheory.ShaAV.MX.Eval.Pole
public import OAI.NumberTheory.ShaAV.NN.Basic
public import OAI.NumberTheory.ShaAV.Smooth.Arc
public import OAI.NumberTheory.ShaAV.Taylor.Index


@[expose] public section
noncomputable section

namespace SAV.MX

open MvPowerSeries

variable (X : AV)

/-- Value of a normalized coordinate monomial on an arc. -/
def wordSeries (b : X.ι → ℂ) (t : X.Arc (Fin X.g)) {n : ℕ} (W : Fin n → X.ι) :
    MvPowerSeries (Fin X.g) ℂ :=
  (∏ i, t.coord (W i)) * (∑ i, C (b i) * t.coord i)⁻¹ ^ n

/-- Packet evaluation on words of length `n` through weight `N`. -/
def wordEval [NNData] (b : X.ι → ℂ) (t : X.Arc (Fin X.g)) (n N : ℕ) :
    Matrix (Taylor.idx X.wt N) (Fin n → X.ι) ℂ :=
  Matrix.of fun i W ↦ coeff i.val (wordSeries X b t W)

/-- Short right inverse for origin packet evaluation.

Here `T` controls the target fractional deficit; the fixed `m`
allows for an upstairs part of the degree when fast-growing
downstairs words are used in a split. The field `F` of definition
is fixed. The enlarged field `K` is for the pole coefficients.
Neither that field nor `T,m` can affect the exceptional primes or
the implicit constant. -/
class WordKit [NNData] : Prop where
  origin (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g]
      (F : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField F] (hF : X.Defined F) :
    ∃ S : Set Nat.Primes, S.Finite ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ (K : OAI.NumberTheory.ShaFiniteness.Amb) (b : X.ι → ℂ), F ≤ K → Pole X K b →
      ∀ (m T : ℕ), 0 < T → ∀ᶠ n : ℕ in Filter.atTop,
        ∀ N, T * N ≤ (T-1) * X.e * (m+n) →
          HasRI (Short K S (c * T^4 * n)) (wordEval X b (X.param.arc 0) n N)

end SAV.MX
