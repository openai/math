module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Unshifted rational diagonal format via matrices over polynomials

See `LiteralDiagonal` for explicit rational-function format (diagonal
of a rational function regular at the origin). We also establish
`IsDiagonal → LiteralDiagonal` (see `DiagonalLaws.literal`).
All arities existential; no bound intended.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative

/-- Diagonal in the matrix format:
`f[n] = u M^n v | coeff (n,…,n)` with `u,v` scalar,
`M` over polynomials. Equivalent picture: diagonal of
`u (1 - Y M)^(-1) v` with one extra variable. -/
def IsDiagonal {A : Type} [CommRing A] (f : PowerSeries A) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (M : Matrix ι ι (MvPolynomial σ A)) (u v : ι → A),
    ∀ n, PowerSeries.coeff n f =
      ∑ i, ∑ j, u i * v j *
        ((M ^ n) i j).coeff (Finsupp.equivFunOnFinite.symm (fun _ => n))

/-- Diagonal of a rational function regular at the origin. The
function is given by P/Q where Q has constant coefficient 1. -/
def LiteralDiagonal {A : Type} [CommRing A] (f : PowerSeries A) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ)
    (g : MvPowerSeries σ A) (P Q : MvPolynomial σ A),
    Q.coeff 0 = 1 ∧
    g * Q = P ∧
    ∀ n, PowerSeries.coeff n f =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (fun _ => n)) g

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative
