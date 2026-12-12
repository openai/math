module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Etale.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling

open MvPolynomial Real MeasureTheory Filter
open scoped Topology TensorProduct BigOperators

def phase {ι : Type} (θ : ι → UnitAddCircle) (i : ι) : ℂ :=
  AddCircle.toCircle (θ i)

/-- Logarithmic Mahler measure. Convention `arch 0 = 0`. -/
def arch {ι : Type} [Finite ι] (P : MvPolynomial ι ℂ) : ℝ :=
  letI := Fintype.ofFinite ι
  ∫ θ, log ‖eval (phase θ) P‖

/-- Height using Mahler measure at infinity and the coefficient sup norm (Gauss
norm) elsewhere. We implement it as an archimedean correction to projective
height. `ma 0 = 0`. -/
def ma {ι K : Type} [Finite ι] [Field K] [NumberField K] (P : MvPolynomial ι K) : ℝ :=
  Arith.projectiveHeight (fun d ↦ P.coeff d) +
    𝔼 σ : K →+* ℂ, (arch (MvPolynomial.map σ P) - log (⨆ d, ‖σ (P.coeff d)‖))

/-- No common nonunit divisor of all coefficients. -/
def Primitive {ι R : Type} [CommRing R] (P : MvPolynomial ι R) : Prop :=
  ∀ c, (∀ d, c ∣ P.coeff d) → IsUnit c

class ArchMahlerLaws : Prop where
  arch_eq {ι : Type} [Fintype ι] (P : MvPolynomial ι ℂ) :
    arch P = ∫ θ, log ‖eval (phase θ) P‖
  ae_ne {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} :
    P ≠ 0 → ∀ᵐ θ, eval (phase θ) P ≠ 0
  integrable_log {ι : Type} [Fintype ι] (P : MvPolynomial ι ℂ) :
    Integrable (fun θ ↦ log ‖eval (phase θ) P‖)
  integrable_arch {ι κ : Type} [Fintype ι] [Finite κ] (P : MvPolynomial κ (MvPolynomial ι ℂ)) :
    Integrable (fun θ ↦ arch (MvPolynomial.map (eval (phase θ)) P))
  integral_arch {ι κ : Type} [Fintype ι] [Finite κ] (P : MvPolynomial κ (MvPolynomial ι ℂ)) :
    (∫ θ, arch (MvPolynomial.map (eval (phase θ)) P)) = arch ((sumAlgEquiv ℂ κ ι).symm P)
  ae_map_ne {ι κ : Type} [Fintype ι] {P : MvPolynomial κ (MvPolynomial ι ℂ)} :
    P ≠ 0 → ∀ᵐ θ, MvPolynomial.map (eval (phase θ)) P ≠ 0
  arch_mul {ι : Type} [Finite ι] {P Q : MvPolynomial ι ℂ} :
    P ≠ 0 → Q ≠ 0 → arch (P * Q) = arch P + arch Q
  arch_C {ι : Type} [Finite ι] (c : ℂ) : arch (C c : MvPolynomial ι ℂ) = log ‖c‖
  arch_rename {ι κ : Type} [Finite ι] [Finite κ] {f : ι → κ}
    (hf : Function.Injective f) (P : MvPolynomial ι ℂ) : arch (rename f P) = arch P
  exp_arch_le {ι : Type} [Finite ι] {P : MvPolynomial ι ℂ} (h : P ≠ 0)
    {r : ℝ} (hr : ∀ θ, ‖eval (phase θ) P‖ ≤ r) : Real.exp (arch P) ≤ r
  coeff_le_exp_arch {ι : Type} [Finite ι] {P : MvPolynomial ι ℂ}
    (d : ι →₀ ℕ) (v : ι → ℕ)
    (hv : ∀ e ∈ P.support, e ≠ d → Finsupp.weight v e < Finsupp.weight v d) :
    ‖P.coeff d‖ ≤ Real.exp (arch P)
  arch_uni {ι : Type} [Unique ι] (P : MvPolynomial ι ℂ) :
    arch P = (uniqueAlgEquiv ℂ ι P).logMahlerMeasure
  exists_weight {ι : Type} [Finite ι] (s : Finset (ι →₀ ℕ)) :
    ∃ v : ι → ℕ, Set.InjOn (fun d : ι →₀ ℕ ↦ Finsupp.weight v d) ↑s

structure Trial (ι : Type) where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  x : ι → K

attribute [instance] Trial.field Trial.nf

abbrev Trial.ev {ι : Type} (t : Trial ι) : MvPolynomial ι ℚ →+* t.K :=
  (MvPolynomial.aeval t.x).toRingHom

structure Sampling (ι : Type) [Finite ι] (T : Type) [CommRing T]
    [Algebra (MvPolynomial ι ℚ) T] (u : Filter (Trial ι)) : Prop where
  neBot : u.NeBot
  integral : ∀ᶠ t in u, ∀ i, IsIntegral ℤ (t.x i)
  small : ∀ᶠ t in u, ∀ (σ : t.K →+* ℂ) i, ‖σ (t.x i)‖ ≤ 2
  dense {p : MvPolynomial ι ℚ} : p ≠ 0 → ∀ᶠ t in u, t.ev p ≠ 0
  domain : ∀ᶠ t : Trial ι in u,
    letI := t.ev.toAlgebra
    IsDomain (t.K ⊗[MvPolynomial ι ℚ] T)
  tendsto_ma {κ : Type} [Finite κ] {P : MvPolynomial κ (MvPolynomial ι ℚ)}
    (h : Primitive P) :
    Tendsto (fun t : Trial ι ↦ ma (MvPolynomial.map t.ev P)) u
      (𝓝 (ma ((sumAlgEquiv ℚ κ ι).symm P)))

def EtaleSamplingExists : Prop :=
  ∀ (ι : Type) [Finite ι] (T : Type) [CommRing T] [Algebra (MvPolynomial ι ℚ) T]
    [Algebra.Etale (MvPolynomial ι ℚ) T] [IsDomain T], ∃ u, Sampling ι T u

/-- The linear form with coefficient vector `x`. -/
def linear {ι R : Type} [Fintype ι] [CommSemiring R] (x : ι → R) : MvPolynomial ι R :=
  ∑ i, C (x i) * X i

/-- Mahler heights: basic identities, and comparison with Weil height on linear forms.
`ma_orbit` measures all conjugates at once: the product of conjugate
linear forms costs `[L : K]` times the height of the linear form. -/
class MahlerHeightLaws : Prop where
  ma_nonneg {ι K : Type} [Finite ι] [Field K] [NumberField K]
    (P : MvPolynomial ι K) : 0 ≤ ma P
  ma_mul {ι K : Type} [Finite ι] [Field K] [NumberField K]
    {P Q : MvPolynomial ι K} (hp : P ≠ 0) (hq : Q ≠ 0) : ma (P * Q) = ma P + ma Q
  ma_map {ι K L : Type} [Finite ι] [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) (P : MvPolynomial ι K) : ma (P.map f) = ma P
  ma_C {ι K : Type} [Finite ι] [Field K] [NumberField K]
    (c : K) : ma (C c : MvPolynomial ι K) = 0
  ma_rename {ι κ K : Type} [Finite ι] [Finite κ] [Field K] [NumberField K]
    {f : ι → κ} (hf : Function.Injective f) (P : MvPolynomial ι K) : ma (rename f P) = ma P
  ma_primitive {ι : Type} [Finite ι] (P : MvPolynomial ι ℤ) (hp : Primitive P) :
    ma (P.map (Int.castRingHom ℚ)) = arch (P.map (Int.castRingHom ℂ))
  arch_linear_lower {ι : Type} [Fintype ι] (x : ι → ℂ) (i : ι) :
    ‖x i‖ ≤ Real.exp (arch (linear x))
  arch_linear_upper {ι : Type} [Fintype ι] {x : ι → ℂ} (hx : x ≠ 0) :
    Real.exp (arch (linear x)) ≤ ∑ i, ‖x i‖
  ma_linear_lower {ι K : Type} [Fintype ι] [Field K] [NumberField K] (x : ι → K) :
    Arith.projectiveHeight x ≤ ma (linear x)
  ma_linear_upper {ι K : Type} [Fintype ι] [Field K] [NumberField K] (x : ι → K) :
    ma (linear x) ≤ Arith.projectiveHeight x + Real.log (Fintype.card ι)
  ma_le {ι K : Type} [Finite ι] [Field K] [NumberField K]
    (P : MvPolynomial ι K) (hp : P ≠ 0) (hi : ∀ d, IsIntegral ℤ (P.coeff d))
    {B : ℝ} (h : ∀ (σ : K →+* ℂ) θ, ‖eval (phase θ) (P.map σ)‖ ≤ Real.exp B) :
    ma P ≤ B
  ma_orbit {ι K L : Type} [Fintype ι] [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (F : Type) [Field F] [IsAlgClosed F] [Algebra K F]
    (x : ι → L) {P : MvPolynomial ι K} (hp : P ≠ 0) :
    let u := ∏ σ : L →ₐ[K] F, linear (σ ∘ x)
    let p := P.map (algebraMap K F)
    (u ∣ p → Module.finrank K L * ma (linear x) ≤ ma P) ∧
      (Associated u p → Module.finrank K L * ma (linear x) = ma P)

end OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling
