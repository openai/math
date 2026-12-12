module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FSpec

/-!
# Selected version

Strengthens the family supplement: the underlying instruction for the
open line does not need to know `b` (or even generators or `P`).
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker
open Filter

variable {k : Type} [Field k] [Algebra k qbar]
  {A : Type} [CommRing A] [Algebra k A]

/-- Rule selecting instructions without extra input. -/
abbrev Rule (a : Point k A) (α : Type) (σ : k →+* ℂ) :=
  ∀ (Y : FinEt k A) (D I : Type)
    [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]
    (M : α → Matrix I I k) (r : ℕ) (_ : Stops M r)
    (_ : D ≃ Sheet Y a) (_ : Sol σ qbar) (L : ℕ),
  Gate (D × I) L qbar

/-- Open line instruction, with selection. `H` is chosen already before
`b` etc. For *any* fixed b and tests, it works in the precision regime as
before. Thus one may also use `b := a` for an original conclusion (and
exponent) independent of b altogether. -/
def Selected : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [Algebra k qbar]
    (l : Line k) (a : Point k l.R)
    (α : Type) [Fintype α] (ω : α → Ω[l.R⁄k])
    (σ : k →+* ℂ) (γ₀ : Loops a σ),
  ∃ H : Rule a α σ,
  ∀ (b : Point k l.R) (ga : Tests a) (gb : Tests b),
  ∃ (c : ℕ) (δ : ℝ), 0 < δ ∧
  ∀ᶠ P : ℝ in atTop,
  ∀ (Y : FinEt k l.R) (_ : GaloisCover Y a)
    (D I : Type) [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I] [Nonempty I]
    (M : α → Matrix I I k) (r : ℕ) (t : Allowed D M r (P^δ))
    (ea : D ≃ Sheet Y a)
    (v : Sol σ qbar)
    (L : ℕ) (_ : P ≤ L),
  let G := H Y D I M r t.stops ea v L
  Conclusion ω ga γ₀ v M ea P r c G ∧
  ∀ eb : D ≃ Sheet Y b, Supplement ω gb M ea eb P (P^δ) r c G

/-- Strong Riemann–Roch instruction theorem. -/
structure StrongClaim : Prop extends Claim where
  selected : Selected

end OAI.NumberTheory.Transcendence.Exponential.RR.F
