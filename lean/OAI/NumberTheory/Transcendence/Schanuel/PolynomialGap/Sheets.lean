module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

open MvPolynomial Metric Filter

variable {ι : Type} [Fintype ι] {m : ℕ}

/-- Weighted sup test for all integer polynomials. Split off fraction
`ρ` of archimedean mass near `a`, rest on fixed bounded part. -/
def Test (a : Fin m → ℂ) (r R ρ : ℝ) : Prop :=
  ∀ P : MvPolynomial (Fin m) ℤ, P ≠ 0 →
    ∃ s ∈ ball a r, AlgebraicIndependent ℚ s ∧
      ∃ t ∈ ball (0 : Fin m → ℂ) R, AlgebraicIndependent ℚ t ∧
        (P.totalDegree : ℝ) ≤ ρ * Real.log ‖aeval s P‖ + (1 - ρ) * Real.log ‖aeval t P‖

/-- One sheet at scale `k`. -/
structure OnSheet (x : ι → ℂ) (idx : Fin m → ι) (k H : ℕ) (ξ R r : ℝ)
    (w : (Fin m → ℂ) → ι → ℂ) : Prop where
  radius : 0 < r
  analytic : AnalyticOnNhd ℂ w (ball (x ∘ idx) r)
  base : ∀ A ∈ ball (x ∘ idx) r, w A ∘ idx = A
  close : ∀ A ∈ ball (x ∘ idx) r, dist (w A) x ≤ Real.exp (- ((k : ℝ) ^ (1 + ξ)))
  root (i : ι) :
    ∃ P : MvPolynomial (Option (Fin m)) ℤ,
      P.totalDegree ≤ H ∧ (∀ j, ‖P.coeff j‖ ≤ Real.exp H) ∧ P ≠ 0 ∧
      ∀ A ∈ ball (x ∘ idx) r, aeval (fun j => j.elim (w A i) A) P = 0
  gap (P : MvPolynomial ι ℤ)
      (hd : (P.totalDegree : ℝ) ≤ (k : ℝ) ^ ξ)
      (hc : ∀ j, ‖P.coeff j‖ ≤ Real.exp ((k : ℝ) ^ ξ)) :
    ∀ A ∈ ball (x ∘ idx) r, aeval (w A) P ≠ 0 →
      Real.exp (- ((k : ℝ) ^ (1 - ξ))) ≤ ‖aeval (w A) P‖
  test : Test (x ∘ idx) r R ((k : ℝ) ^ (-(1 - ξ)))

/-- Sheets along scales going to infinity. -/
structure Family (x : ι → ℂ) (idx : Fin m → ι) where
  indep : AlgebraicIndependent ℚ (x ∘ idx)
  ξ : ℝ
  hξ : ξ ∈ Set.Ioo (0 : ℝ) 1
  R : ℝ
  hR : 1 ≤ R
  k : ℕ → ℕ
  k_large (n) : 2 ≤ k n
  scales : Tendsto k atTop atTop
  H : ℕ → ℕ
  hH (n) : 1 ≤ H n
  subpower (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, (H n : ℝ) ≤ (k n : ℝ) ^ ε
  r : ℕ → ℝ
  w : ℕ → (Fin m → ℂ) → ι → ℂ
  sheet (n) : OnSheet x idx (k n) (H n) ξ R (r n) (w n)

class Sheets : Prop where
  has {ι : Type} [Fintype ι] (x : ι → ℂ) (i : ι) (ht : Transcendental ℚ (x i)) :
    ∃ (m : ℕ) (idx : Fin m → ι), i ∈ Set.range idx ∧ Nonempty (Family x idx)

/-- The equation condition at one point. -/
def SizedRoot (A : Fin m → ℂ) (H : ℕ) (z : ℂ) : Prop :=
  ∃ P : MvPolynomial (Option (Fin m)) ℤ,
    P.totalDegree ≤ H ∧ (∀ j, ‖P.coeff j‖ ≤ Real.exp H) ∧ P ≠ 0 ∧
    aeval (fun j => j.elim z A) P = 0

lemma OnSheet.sizedRoot {x : ι → ℂ} {idx : Fin m → ι} {k H : ℕ} {ξ R r : ℝ}
    {w : (Fin m → ℂ) → ι → ℂ} (h : OnSheet x idx k H ξ R r w)
    {A} (ha : A ∈ ball (x ∘ idx) r) (i : ι) : SizedRoot A H (w A i) := by
  obtain ⟨P,d,c,v,p⟩ := h.root i
  exact ⟨P,d,c,v,p A ha⟩

end OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap
