module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffArithmetic
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial

/-!
# Effective semialgebraic descriptions of polynomial evaluation maps

For a polynomial over R, a family of homs R → S with effective
description on each coefficient (uniformly), and a family of points
in S with effective description at each variable (uniformly), we
compute evaluation over S as a family. The `aeval` rules ask for
description of `algebraMap` on each coefficient as a constant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective


namespace esa

variable [ESABase]

section Mv

open MvPolynomial

@[effect] theorem mv_eval₂ :
    Can (ECODE D S,
      ALL (R σ : Type) [CommSemiring R] [CommSemiring S] [ERep R] [ERep σ],
      saAdd S ⟶ₑ saMul S ⟶ₑ
      ALL f : D → R →+* S, (INPUT r, esa (fun x => f x r)) ⟶ₑ
      ALL g : D → σ → S, (INPUT i, esa (fun x => g x i)) ⟶ₑ
      INPUT p, esa (fun x => eval₂ (f x) (g x) p)) := by
  eff_intro' D S R σ f g
  eff_apply Mv.can_induction R σ (fun p => esa (fun x => eval₂ (f x) (g x) p))
  · simp only [eval₂_zero]; esa_eff
  · simp only [eval₂_C]; esa_eff
  · simp only [eval₂_add]; esa_eff
  · simp only [eval₂_mul, eval₂_X]; esa_eff

@[effect] theorem mv_eval₂Hom :
    Can (ECODE D S,
      ALL (R σ : Type) [CommSemiring R] [CommSemiring S] [ERep R] [ERep σ],
      saAdd S ⟶ₑ saMul S ⟶ₑ
      ALL f : D → R →+* S, (INPUT r, esa (fun x => f x r)) ⟶ₑ
      ALL g : D → σ → S, (INPUT i, esa (fun x => g x i)) ⟶ₑ
      INPUT p, esa (fun x => eval₂Hom (f x) (g x) p)) :=
  mv_eval₂

@[effect] theorem mv_aeval :
    Can (ECODE D S,
      ALL (R σ : Type) [CommSemiring R] [CommSemiring S] [Algebra R S] [ERep R] [ERep σ],
      saAdd S ⟶ₑ saMul S ⟶ₑ
      (INPUT r, esaC (algebraMap R S r)) ⟶ₑ
      ALL g : D → σ → S, (INPUT i, esa (fun x => g x i)) ⟶ₑ
      INPUT p : MvPolynomial σ R, esa (fun x => aeval (g x) p)) := by
  simp only [aeval_def]
  esa_eff

end Mv

section Poly

open Polynomial

@[effect] theorem poly_eval₂ :
    Can (ECODE D S, ALL (R : Type) [Semiring R] [Semiring S] [ERep R],
      saAdd S ⟶ₑ saMul S ⟶ₑ
      ALL f : D → R →+* S, (INPUT r, esa (fun x => f x r)) ⟶ₑ
      SAINPUT g : D → S,
      INPUT p, esa (fun x => eval₂ (f x) (g x) p)) := by
  eff_intro' D S R f g
  eff_apply Poly.can_induction R (fun p => esa (fun x => eval₂ (f x) (g x) p))
  · simp only [eval₂_zero]; esa_eff
  · simp only [eval₂_monomial]; esa_eff
  · simp only [eval₂_add]; esa_eff

@[effect] theorem poly_eval₂RingHom :
    Can (ECODE D S, ALL (R : Type) [Semiring R] [CommSemiring S] [ERep R],
      saAdd S ⟶ₑ saMul S ⟶ₑ
      ALL f : D → R →+* S, (INPUT r, esa (fun x => f x r)) ⟶ₑ
      SAINPUT g : D → S,
      INPUT p, esa (fun x => eval₂RingHom (f x) (g x) p)) := by
  simp only [coe_eval₂RingHom]
  esa_eff

@[effect] theorem poly_aeval :
    Can (ECODE D S, ALL (R : Type) [CommSemiring R] [Semiring S] [Algebra R S] [ERep R],
      saAdd S ⟶ₑ saMul S ⟶ₑ
      (INPUT r, esaC (algebraMap R S r)) ⟶ₑ
      SAINPUT g : D → S,
      INPUT p : Polynomial R, esa (fun x => aeval (g x) p)) := by
  simp only [aeval_def]
  esa_eff

end Poly

@[effect] theorem algebraMap_nat :
    Can (ECODE S, ALL [Semiring S], saAdd S ⟶ₑ saMul S ⟶ₑ
      INPUT z : ℕ, esaC (algebraMap ℕ S z)) := by
  simp only [eq_natCast]
  esa_eff

@[effect] theorem algebraMap_int :
    Can (ECODE S, ALL [Ring S], saRing S ⟶ₑ
      INPUT z : ℤ, esaC (algebraMap ℤ S z)) := by
  simp only [eq_intCast]
  esa_eff

@[effect] theorem int_castRingHom :
    Can (ECODE S, ALL [Ring S], saRing S ⟶ₑ
      INPUT z : ℤ, esaC (Int.castRingHom S z)) := by
  simp only [Int.coe_castRingHom]
  esa_eff

@[effect] theorem algebraMap_rat :
    Can (ECODE S, ALL [DivisionRing S] [Algebra ℚ S], saRing S ⟶ₑ saInv S ⟶ₑ
      INPUT r : ℚ, esaC (algebraMap ℚ S r)) := by
  simp only [eq_ratCast]
  esa_eff

example :
    Can (INPUT n, INPUT p : MvPolynomial (Fin n) ℚ,
      esa (fun x : Fin n → ℝ => MvPolynomial.aeval x p)) := by
  esa_eff

end esa
end OAI.NumberTheory.Transcendence.Effective
