module

public import Mathlib.NumberTheory.Padics.Complex
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Eliminate
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets

/-!
# Families of p-adic algebraic approximations

At each scale, a tuple is approximated by a nearby solution of bounded integral
polynomial equations over a fixed algebraically independent subtuple. We record
both the root and derivative bounds, as well as a weighted test comparing
polynomial evaluation on a p-adic ball and a complex ball.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation

open MvPolynomial Metric Filter Arith.Elim

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {m : ℕ}

/-- Weighted sup test for all integer polynomials. -/
def Test (a : Fin m → ℂ_[p]) (r R ρ : ℝ) : Prop :=
  ∀ P : MvPolynomial (Fin m) ℤ, P ≠ 0 →
    ∃ s ∈ ball a r, AlgebraicIndependent ℚ s ∧
      ∃ t ∈ ball (0 : Fin m → ℂ) R, AlgebraicIndependent ℚ t ∧
        0 ≤ ρ * Real.log ‖aeval s P‖ + Real.log ‖aeval t P‖

/-- An approximation at scale `k`, with bounded root relations and polynomial separation. -/
structure IsApproximation (x : ι → ℂ_[p]) (idx : Fin m → ι) (k H : ℕ) (ξ R : ℝ)
    (w : ι → ℂ_[p]) : Prop where
  base : w ∘ idx = x ∘ idx
  close : dist w x ≤ Real.exp (- ((k : ℝ) ^ (1 + 4 * ξ)))
  root (i : ι) :
    ∃ P : MvPolynomial (Option (Fin m)) ℤ,
      P.totalDegree ≤ H ∧ (∀ j, ‖P.coeff j‖ ≤ Real.exp H) ∧ P ≠ 0 ∧
      (atTuple (x ∘ idx) P).IsRoot (w i) ∧
      Real.exp (- ((k : ℝ) ^ (1 - ξ))) ≤
        ‖(atTuple (x ∘ idx) P).derivative.eval (w i)‖
  gap (P : MvPolynomial ι ℤ)
      (hd : (P.totalDegree : ℝ) ≤ (k : ℝ) ^ ξ)
      (hc : ∀ j, ‖P.coeff j‖ ≤ Real.exp ((k : ℝ) ^ ξ)) :
    aeval w P ≠ 0 →
      Real.exp (- ((k : ℝ) ^ (1 - ξ))) ≤ ‖aeval w P‖
  test : Test (x ∘ idx) (Real.exp (- ((k : ℝ) ^ (1 + 4 * ξ)))) R ((k : ℝ) ^ (ξ - 1))

/-- Approximations with a common algebraically independent base and scales tending to infinity. -/
structure Family (x : ι → ℂ_[p]) (idx : Fin m → ι) where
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
  w : ℕ → ι → ℂ_[p]
  sheet (n) : IsApproximation x idx (k n) (H n) ξ R (w n)

class HasApproximationFamilies : Prop where
  exists_family {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (x : ι → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ 1)
      (i : ι) (ht : Transcendental ℚ (x i)) :
    ∃ (m : ℕ) (idx : Fin m → ι), i ∈ Set.range idx ∧ Nonempty (Family x idx)

open OAI.NumberTheory.Transcendence.Schanuel

lemma IsApproximation.sizedRoot {x : ι → ℂ_[p]} {idx : Fin m → ι} {k H : ℕ} {ξ R : ℝ}
    {w : ι → ℂ_[p]} (h : IsApproximation x idx k H ξ R w)
    (σ : ℂ_[p] ≃ₐ[ℚ] ℂ) (i : ι) :
    PolynomialGap.SizedRoot (σ ∘ x ∘ idx) H (σ (w i)) := by
  obtain ⟨P,d,c,v,u,-⟩ := h.root i
  rw [Polynomial.IsRoot, eval_atTuple] at u
  refine ⟨P,d,c,v,?_⟩
  have he := congrArg (σ.toAlgHom.restrictScalars ℤ) u
  rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at he
  rw [show (fun j : Option (Fin m) => j.elim (σ (w i)) (σ ∘ x ∘ idx)) =
    σ ∘ snoc (x ∘ idx) (w i) from funext (by rintro (_ | _) <;> rfl)]
  exact he

end OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation
