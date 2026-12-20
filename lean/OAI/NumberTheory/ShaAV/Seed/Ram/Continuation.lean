module

public import OAI.NumberTheory.ShaFiniteness.Pad.API

/-!
# Approximate continuation on a highly ramified branch
-/

public section

namespace SAV

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Real

variable {p : Nat.Primes}

/-- An approximate continuation from the valuation ring of `L ⊔ ur e` over
the base `K ⊔ ur e`. We record polynomial compatibility by a subring of
pairs: any polynomial relation on one projection still holds on the other
projection, up to the error `ε`. See `Continuation.eval_le`.

The function is extended to all of ℂ as a convenience; algebraic compatibility
is asserted only on the valuation ring. -/
structure Continuation (K L : Amb) (e : Pad p) (ε : ℝ) (φ : ℂ → ℂ) : Prop where
  fixes {x : ℂ} (hx : x ∈ K ⊔ ur e) : φ x = x
  norm (x : ℂ) : ‖e (φ x)‖ = ‖e x‖
  residue {x : ℂ} (hx : ‖e x‖ ≤ 1) : ‖e (φ x - x)‖ < 1
  compatible : ∃ R : Subring (ℂ × ℂ),
    (∀ x ∈ K ⊔ ur e, ‖e x‖ ≤ 1 → (x, x) ∈ R) ∧
    (∀ x ∈ L ⊔ ur e, ‖e x‖ ≤ 1 → (x, φ x) ∈ R) ∧
    ∀ {x y}, (x, y) ∈ R → ‖e (y - φ x)‖ ≤ ε

namespace Continuation

variable {K L : Amb} {e : Pad p} {ε : ℝ} {φ : ℂ → ℂ}

lemma zero (h : Continuation K L e ε φ) : φ 0 = 0 := h.fixes (zero_mem _)
lemma one (h : Continuation K L e ε φ) : φ 1 = 1 := h.fixes (one_mem _)

variable {ι : Type*} {P : MvPolynomial ι ℂ} {z : ι → ℂ}

lemma eval_approx (h : Continuation K L e ε φ)
    (hP : ∀ d, P.coeff d ∈ K ⊔ ur e) (hPn : ∀ d, ‖e (P.coeff d)‖ ≤ 1)
    (hz : ∀ i, z i ∈ L ⊔ ur e) (hzn : ∀ i, ‖e (z i)‖ ≤ 1) :
    ‖e (P.eval (φ ∘ z) - φ (P.eval z))‖ ≤ ε := by
  obtain ⟨R, hc, hg, hb⟩ := h.compatible
  apply hb
  have he : (P.eval z, P.eval (φ ∘ z)) =
      ∑ d ∈ P.support, (P.coeff d, P.coeff d) * ∏ i ∈ d.support, (z i, φ (z i)) ^ d i := by
    ext <;> simp [MvPolynomial.eval_eq, Prod.fst_sum, Prod.snd_sum, Prod.fst_prod, Prod.snd_prod]
  rw [he]
  exact sum_mem fun d _ => mul_mem (hc _ (hP d) (hPn d))
    (prod_mem fun i _ => pow_mem (hg _ (hz i) (hzn i)) _)

lemma eval_le (h : Continuation K L e ε φ)
    (hP : ∀ d, P.coeff d ∈ K ⊔ ur e) (hPn : ∀ d, ‖e (P.coeff d)‖ ≤ 1)
    (hz : ∀ i, z i ∈ L ⊔ ur e) (hzn : ∀ i, ‖e (z i)‖ ≤ 1) :
    ‖e (P.eval (φ ∘ z))‖ ≤ max ‖e (P.eval z)‖ ε := by
  rw [← sub_add_cancel (P.eval _) (φ (P.eval z)), map_add, max_comm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (h.eval_approx hP hPn hz hzn) (h.norm _).le)

end Continuation
end SAV
