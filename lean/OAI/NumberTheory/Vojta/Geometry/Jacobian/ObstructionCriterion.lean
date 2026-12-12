module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
public import OAI.NumberTheory.ABC.Witt.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

variable {σ α : Type}

/-- Local charge of a choice of alternative.
We will apply the bound to a place-dependent choice. -/
def charge [Fintype σ] (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ)
    (x : σ → ℤ) (a : α) (v : Place ℚ) : ℝ :=
  log (v.abv (eval x (q a) : ℚ)) + Gauge.arch v (∑ i, c a i * log (x i))


variable {m p : ℕ} [Fact p.Prime]

/-- Agreement (budget parameter `δ`) with each alternative, on the given set of points. -/
def Reps [DecidableEq σ] (pts : Set (σ → ℤ)) (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ)
    (D : ℕ) (δ : ℝ) (Ψ : WP σ (m+1) (ZMod p)) : Prop :=
  ∀ a, ∃ R : WP σ (m+1) (ZMod p),
    (∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (c a i * D) R) ∧
    ∀ x ∈ pts, Jet (fun i => (x i : W p (m+1) (ZMod p))) (δ * D)
      (aeval (fun i => X (i, 0)) (q a) ^ D * R) Ψ

/-- Arithmetic transfer. The witnesses agree with a nonzero polynomial on a subtuple;
the arithmetic conclusion excludes the zeros of a polynomial on (only) that subtuple.
The `pts` admitted at a prime may vary (e.g. all coordinates with certain denominators
nonvanishing mod p). -/
def ArithmeticObstruction : Prop :=
  ∀ {σ α τ : Type} [Fintype σ] [DecidableEq σ] [Fintype α] [Nontrivial α] [Fintype τ]
    (pr : τ → σ) (_ : Function.Injective pr)
    (pts : ℕ → Set (σ → ℤ)) (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ),
    (∀ a i, 0 ≤ c a i) →
    ∀ (m : ℕ) (δ B : ℝ), 10^6 ≤ m+1 → 0 < δ → 0 < B →
    (∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ m
      ∃ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧
        Reps (pts p) q c D δ (rename (Prod.map pr id) Ψ)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧ ∃ H₀ : ℝ,
      ∀ H ≥ H₀, ∀ x : σ → ℤ, (∀ᶠ p in atTop, p.Prime → x ∈ pts p) →
        (∀ i, |(x i : ℝ)| ≤ exp H) → eval (x ∘ pr) g ≠ 0 →
        (∀ a, eval x (q a) ≠ 0) →
        ∀ a : Place ℚ → α, -ε * H ≤ Gauge.mean fun v => charge q c x (a v) v

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
