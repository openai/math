module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Certificate
public import OAI.NumberTheory.Langlands.FlagChain.ChainPressure
public import OAI.NumberTheory.Langlands.Degree.DegreeEnergy

/-!
# Sliding variation inequality

Paper 2 real multiplicities. Fix any vertical degree and finite grading
there, and a family of horizontal degrees (on a possibly larger lattice)
with corresponding grading of the same masses. Assume there is a certificate,
as in `Certificate`: the variation of grade price pressure at horizontal
probes x, tested along arbitrarily fine sweep paths and velocity-varying
difference quotients, is controlled by a known mixed term and the calls
for the vertical sliced degrees. The theorem bounds the horizontal residual
variance in terms of the vertical one and the predicted means.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

universe u v w

variable {n : ℕ} {L : Type*} [CompleteLattice L] [Ranked L]

abbrev piece (C : FlagChain L n) (D : Degree L) (h : ∀ i, D (C.cut i) ≠ ⊥)
    (i : Fin n) : Degree (C.Cell i) :=
  D.slice (C.le i) (h _) (h _)

/-- Sum of unhalved energies minus squared means (the latter specified). -/
def residual [CutOK L] (C : FlagChain L n) (D : Degree L) (h : ∀ i, D (C.cut i) ≠ ⊥)
    (b : Fin n → ℝ) : ℝ :=
  ∑ i, ((piece C D h i).energy.toReal - C.mass i * b i ^ 2)

/-- Sliding estimate. `L, C, H` are horizontal; `M, K, V` vertical.
All bilinear forms used via their quadratic forms.
Typical `k`: inverse of quadratic rent at x. -/
class Theorem : Prop where
  bound {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {L : Type v} [CompleteLattice L] [Ranked L] [CutOK L]
      {M : Type w} [CompleteLattice M] [Ranked M] [CutOK M]
      {n : ℕ}
      (C : FlagChain L n) (H : E → Degree L)
      (K : FlagChain M n) (V : Degree M)
      (hc : ∀ x i, H x (C.cut i) ≠ ⊥) (hv : ∀ i, V (K.cut i) ≠ ⊥)
      (mass : ∀ i, C.mass i = K.mass i)
      (m : Fin n → (E →ₗ[ℝ] E →ₗ[ℝ] ℝ)) (b : Fin n → ℝ)
      (means : ∀ x i, (piece C (H x) (hc x) i).total = C.mass i * m i x x)
      (av : ∀ i, (piece K V hv i).total = K.mass i * b i)
      (fin : ∀ i, (piece K V hv i).energy ≠ ⊤)
      (D e : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
      (B : ℝ) (hB : 0 ≤ B)
      (support_pos : ∀ x, (H x).profit (B * ‖x‖^2) = 0)
      (support_neg : ∀ x, (H x).profit (-(B * ‖x‖^2)) =
        (H x).total + (B * ‖x‖^2) * rk (⊤ : L))
      (cert : Certificate (fun x => C.pressure (H x))
        (fun v => D v v) (fun x => e x x)
        (fun i => (piece K V hv i).total) (fun i => (piece K V hv i).profit) B)
      (x : E) :
      (∀ i, (piece C (H x) (hc x) i).energy ≠ ⊤) ∧
      ∀ (a : Fin n → E) (k : ℝ), 0 < k → k * D x x ≤ 1 →
        e x x +
          (∑ i, C.mass i *
            (m i x (a i) + m i (a i) x - D (a i) (a i) - b i * m i x x)) +
          (k/2) * residual C (H x) (hc x) (fun i => m i x x)
        ≤ residual K V hv b / (2*k)
