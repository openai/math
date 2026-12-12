module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Base
public import OAI.NumberTheory.Transcendence.Exponential.CM.Type

/-!
# CM interfaces

All spectral definitions are on homology, as in CMType.Pure.

The rectangle method: for p,q and r,s two diagonals of a rectangle
of CM types on E (more precisely, p+q=r+s), a single Siegel slice
contains two dense sets of CM points. One dense set sees a fixed
bivector x as a wedge v ∧ w with types p,q respectively; the other
similarly for r,s. At every point of the slice, x at any embedding
has fixed Hodge type (sum of the types of v,w). For a holomorphic
rectangle, this family forces a multiplicative relation between
the four CM periods, via the theta algebraic dimension bound
enhanced by a determinant observable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open NumberField

variable {g : ℕ}

/-- Spectral criterion: pure vectors span after taking all embeddings. -/
def IsCM (τ : Mat g) (E : Type) [Field E] : Prop :=
  Submodule.span ℂ
    {u | ∃ (p : CMType E) (v : Idx g → E) (σ : E →+* ℂ), p.Pure (C τ) v ∧ u = σ ∘ v} = ⊤

/-- Rank-one CM realization. -/
class RealizeType : Prop where
  realize {E : Type} [Field E] [NumberField E] [IsCMField E] (p : CMType E) :
    ∃ (g : ℕ) (τ : Mat g) (v : Idx g → E), IsSiegel τ ∧ v ≠ 0 ∧ p.Pure (C τ) v ∧
      (∃ b : Module.Basis (E →+* ℂ) ℂ (Idx g → ℂ), ∀ σ, b σ = σ ∘ v) ∧
      IsCM τ E

/-- Existential spectral criterion with a Galois CM field. -/
def IsCMPoint (τ : Mat g) : Prop :=
  ∃ E : IntermediateField ℚ ℂ, ∃ _ : NumberField E, IsCMField E ∧ IsGalois ℚ E ∧ IsCM τ E

/-- CM density. -/
class CMDensity : Prop where
  density {g : ℕ} (D : Loc g) : loc D ⊆ closure {τ ∈ loc D | IsCMPoint τ}

def bivector {n E : Type*} [Field E] (v w : n → E) : Matrix n n E :=
  vecMulVec v w - vecMulVec w v

def RectPoint {E : Type} [Field E] (x : Matrix (Idx g) (Idx g) E) (p q : CMType E)
    (τ : Mat g) : Prop :=
  IsCM τ E ∧ ∃ v w, p.Pure (C τ) v ∧ q.Pure (C τ) w ∧ bivector v w = x

/-- The rectangle family. -/
class RectFamily : Prop where
  rectangle {E : Type} [Field E] [NumberField E] [IsCMField E] (p q r s : CMType E)
      (h : p.delta + q.delta = r.delta + s.delta) :
    ∃ (g : ℕ) (D : Loc g) (x : Matrix (Idx g) (Idx g) E), x ≠ 0 ∧ (loc D).Nonempty ∧
      loc D ⊆ closure {τ ∈ loc D | RectPoint x p q τ} ∧
      loc D ⊆ closure {τ ∈ loc D | RectPoint x r s τ} ∧
      ∀ τ ∈ loc D, ∀ σ : E →+* ℂ,
        let A := (C τ).map Complex.ofReal
        A * (x.map σ) + (x.map σ) * Aᵀ = (p.weight σ + q.weight σ) • (x.map σ)

/-- CM implies arithmeticity (separate development). -/
class CMArithmetic : Prop where
  arithmetic {g : ℕ} (E : Type) [Field E] [NumberField E] [IsCMField E]
    {τ : Mat g} (hτ : IsSiegel τ) (h : IsCM τ E) : IsArithmetic τ

/-- Rectangle period theorem. The period symbol c(p) should have this
property: for pure v of type p (containing σ), the derivative at zero
of any regular, nonvanishing theta ratio, in direction W(τ)σ(v), is an
algebraic multiple of c(p). This is tested on arithmetic CM points. -/
class RectPeriod : Prop where
  period {E : Type} [Field E] [NumberField E] [IsCMField E] (σ : E →+* ℂ)
      (c : CMType E → ℂ) (hne : ∀ p, σ ∈ p → c p ≠ 0)
      (hper : ∀ (p : CMType E), σ ∈ p →
        ∀ {g} (τ : Mat g), IsSiegel τ → IsCM τ E → IsArithmetic τ →
        ∀ v, p.Pure (C τ) v → v ≠ 0 →
        ∀ a b : TChar g, θ₀ a τ ≠ 0 → θ₀ b τ ≠ 0 →
        (fderiv ℂ (fun z => θχ a τ z / θχ b τ z) 0 (W τ *ᵥ (σ ∘ v))) / c p ∈ qbar)
      (p q r s : CMType E) (hp : σ ∈ p) (hq : σ ∈ q) (hr : σ ∈ r) (hs : σ ∈ s)
      (h : p.delta + q.delta = r.delta + s.delta) :
    c p * c q / (c r * c s) ∈ qbar

end OAI.NumberTheory.Transcendence.Exponential.Siegel
