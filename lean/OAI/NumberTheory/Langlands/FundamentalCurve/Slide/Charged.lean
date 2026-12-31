module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.VarAPI

/-!
# Sliding estimate with a charge

Variant for probing a competitor in a price sandwich.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

universe u v w

variable {n : ℕ} {E : Type*}

/-- Penalty term for probing charge, using a pinned value.

The pinned value (`pin i x mid ℓ`) represents a net score available at
the relevant horizontal grade, including cost at the midpoint price and
loss from mismatching a charged cut, at rate ℓ/2 per rank. -/
def pinPenalty
    (W : E → Price n → ℝ) (mass : Fin n → ℝ)
    (m : Fin n → E → ℝ) -- average score (not total)
    (M : ℝ) (c : Fin n → ℝ) (pin : Fin n → E → ℝ → ℝ → ℝ)
    (x : E) (p q : Price n) (i : Fin n) (ℓ : ℝ) : ℝ :=
  M * max (max 0 (W x q - W x p - ℓ * (mass i - c i)))
    (pin i x ((p i + q i)/2) ℓ + ℓ/2 * c i +
      (∑ j, if j < i then mass j * (m j x - p j) else 0) - W x p)

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Sum of unhalved energies about the given centers. -/
def cost [CutOK L] (C : FlagChain L n) (D : Degree L) (h : ∀ i, D (C.cut i) ≠ ⊥)
    (b : Fin n → ℝ) : ℝ :=
  ∑ i, ((piece C D h i).energy.toReal - 2 * b i * (piece C D h i).total + C.mass i * b i ^ 2)

/-- First absolute moment cost: call + put. -/
def coreCost (C : FlagChain L n) (D : Degree L) (h : ∀ i, D (C.cut i) ≠ ⊥)
    (b : Fin n → ℝ) : ℝ :=
  ∑ i, (2 * (piece C D h i).profit (b i) - (piece C D h i).total + C.mass i * b i)

def pieceCost [CutOK L] (C : FlagChain L n) (V : ∀ i, Degree (C.Cell i))
    (b : Fin n → ℝ) : ℝ :=
  ∑ i, ((V i).energy.toReal - 2 * b i * (V i).total + C.mass i * b i ^ 2)

def pieceCoreCost (C : FlagChain L n) (V : ∀ i, Degree (C.Cell i))
    (b : Fin n → ℝ) : ℝ :=
  ∑ i, (2 * (V i).profit (b i) - (V i).total + C.mass i * b i)

/-- Charged sliding estimate. Vertical calls are from the *tilted* degree V;
`y` are original totals, `c` charge masses. Basic horizontal variance bound
assumed near the given point. -/
class ChargedTheorem : Prop where
  bound {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {L : Type v} [CompleteLattice L] [Ranked L] [CutOK L]
      {L' : Type w} [CompleteLattice L'] [Ranked L'] [CutOK L']
      {n : ℕ}
      (C : FlagChain L n) (H : E → Degree L)
      (K : FlagChain L' n) (V : ∀ i, Degree (K.Cell i))
      (hc : ∀ x i, H x (C.cut i) ≠ ⊥)
      (mass : ∀ i, C.mass i = K.mass i)
      (m : Fin n → (E →ₗ[ℝ] E →ₗ[ℝ] ℝ))
      (means : ∀ x i, (piece C (H x) (hc x) i).total = C.mass i * m i x x)
      (fin : ∀ i, (V i).energy ≠ ⊤)
      (D e : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
      (B : ℝ) (hB : 0 ≤ B)
      (support_pos : ∀ x, (H x).profit (B * ‖x‖^2) = 0)
      (support_neg : ∀ x, (H x).profit (-(B * ‖x‖^2)) =
        (H x).total + (B * ‖x‖^2) * rk (⊤ : L))
      (M : ℝ) (hM : 0 ≤ M) (c y : Fin n → ℝ)
      (totals : ∀ i, (V i).total = y i + M * c i)
      (pin : Fin n → E → ℝ → ℝ → ℝ)
      (cont : ∀ (i) (ℓ : ℝ), 0 < ℓ → Continuous (fun z : E × ℝ => pin i z.1 z.2 ℓ))
      (mp : ∀ i x (s t ℓ : ℝ), 0 < ℓ → 2 * pin i x s ℓ ≤
        pin i x (s+t) ℓ + pin i x (s-t) ℓ)
      (cert : Certificate (fun x => C.pressure (H x))
        (fun v => D v v) (fun x => e x x)
        y (fun i => (V i).profit) B
        (pinPenalty (fun x => C.pressure (H x)) C.mass (fun i x => m i x x) M c pin))
      (x : E) (u : Fin n → E) (g a : Fin n → ℝ) (A T k : ℝ) (hT : 0 < T) (hk : 0 < k)
      (avg : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in nhds x, (∀ i, (piece C (H z) (hc z) i).energy ≠ ⊤) ∧
        cost C (H z) (hc z) g ≤ A + ε) :
      e x x +
        (∑ i, (C.mass i *
          (m i x (u i) + m i (u i) x - D (u i) (u i) - a i * (m i x x - g i)) -
          g i * y i)) +
        M * (∑ i, pin i x (g i) (2*T))
      ≤ k/2 * A + pieceCost K V a / (2*k) + T * pieceCoreCost K V a + M * A / (4*T)
