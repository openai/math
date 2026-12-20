module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Wind
public import OAI.NumberTheory.RankCircuits.XL.Auto.Divs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

/-- Polynomial approximation of matrix coefficients. -/
class Beam : Prop where
  lift : ∀ {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
    {W : Kq p →* End ℤ_[p] H} {x : H} {d : ℕ},
    3 ≤ p.val → (∃ n, FixedBall W n x) → (∀ u, W (GL2.scalar u) x = x) →
    Cool (kPieces W) d x →
    ∀ ℓ : H →ₗ[ℤ_[p]] Divs p, ∃ P : MvPolynomial (Fin 4) ℚ_[p], P.totalDegree ≤ 10*d ∧
      ∀ g ∈ ball p 2, Divs.reduce p (MvPolynomial.eval (fun i => ((entries g i : ℤ_[p]) : ℚ_[p])) P) =
        ℓ (W g x)

end OAI.NumberTheory.RankCircuits.XL.Iw
