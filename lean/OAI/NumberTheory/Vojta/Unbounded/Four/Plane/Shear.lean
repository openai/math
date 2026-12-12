module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.CoordinateRing
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Algebra.Polynomial.AlgebraMap
import OAI.NumberTheory.Transcendence.Shared.EffectiveNull.Linear
import OAI.NumberTheory.ABC.Curve.HomogeneousEvaluation

/-!
# A generic slope for a plane equation

For slope a project via z = y - a x. In (z,x) coordinates the equation
is irreducible as before, and for all but finitely many slopes the x-degree
is the total degree. We use the line restriction formula in
`Transcendence.EffectiveNull.LinearNormalization` and `ABC.Curve.eval_smul`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve
open Polynomial Filter

/-- Projection coordinate function evaluated at r. -/
@[expose] def proj (a : K) {R : Type} [CommRing R] [Algebra K R] (r : Fin 2 → R) : R :=
  r 1 - algebraMap K R a * r 0

private def shearHom (a : K) : Poly →ₐ[K] K[X][X] :=
  MvPolynomial.aeval ![X, C X + algebraMap K _ a * X]

private lemma eval_shearHom (a : K) {R : Type} [CommRing R] [Algebra K R]
    (r : Fin 2 → R) :
    (aevalTower (aeval (proj a r)) (r 0)).comp (shearHom a) = MvPolynomial.aeval r := by
  ext i
  rw [AlgHom.comp_apply, shearHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  fin_cases i
  · exact aevalTower_X _ _
  · change aevalTower _ _ (C X + _) = _
    rw [map_add, aevalTower_C, aeval_X, map_mul, AlgHom.commutes, aevalTower_X]
    exact sub_add_cancel ..

/-- Shear to projected coordinates (z,x). -/
def shear (a : K) : Poly ≃ₐ[K] K[X][X] :=
  AlgEquiv.ofAlgHom (shearHom a)
    (aevalTower (aeval (proj a MvPolynomial.X)) (MvPolynomial.X 0))
    (by
      apply algHom_ext'
      · apply algHom_ext
        change (shearHom a) (aevalTower (aeval (proj a MvPolynomial.X)) _ (C X)) = C X
        rw [aevalTower_C, aeval_X, proj, map_sub, map_mul, AlgHom.commutes, shearHom,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact add_sub_cancel_right ..
      · change (shearHom a) (aevalTower (aeval (proj a MvPolynomial.X)) _ X) = X
        rw [aevalTower_X, shearHom, MvPolynomial.aeval_X]
        rfl)
    (by rw [eval_shearHom]; ext1; apply MvPolynomial.aeval_X)

lemma eval_shear (a : K) {R : Type} [CommRing R] [Algebra K R]
    (r : Fin 2 → R) (p : Poly) :
    aevalTower (aeval (proj a r)) (r 0) (shear a p) = MvPolynomial.aeval r p :=
  DFunLike.congr_fun (eval_shearHom a r) p

open OAI.NumberTheory.Transcendence.EffectiveNull.LinearNormalization

private lemma generic_direction (s : Curve) :
    ∀ᶠ a : K in cofinite, MvPolynomial.eval ![1,a]
      (MvPolynomial.homogeneousComponent s.m s.poly) ≠ 0 := by
  let q := MvPolynomial.homogeneousComponent s.m s.poly
  let p : K[X] := MvPolynomial.aeval ![1,X] q
  have he (a : K) : p.eval a = MvPolynomial.eval ![1,a] q := by
    rw [← coe_aeval_eq_eval]
    unfold p
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    funext i
    fin_cases i <;> simp
  have hp : p ≠ 0 := by
    obtain ⟨v, hv, hv'⟩ := exists_direction s.valid.irr.ne_zero
    have hvscale : v 0 • ![1,v 1 / v 0] = v := by
      funext i
      fin_cases i <;> simp
      rw [mul_comm, div_mul_cancel₀ _ hv]
    intro h
    apply hv'
    rw [← hvscale, OAI.NumberTheory.ABC.Curve.eval_smul (MvPolynomial.homogeneousComponent_isHomogeneous ..)]
    change v 0 ^ s.m * MvPolynomial.eval ![1,v 1 / v 0] q = 0
    rw [← he, h, eval_zero, mul_zero]
  rw [eventually_cofinite]
  exact (finite_setOfPred_isRoot hp).subset (fun a ha => show p.eval a = 0 from
    (he a).trans (not_ne_iff.mp ha))

lemma generic_shear_degree (s : Curve) :
    ∀ᶠ a : K in cofinite, (shear a s.poly).natDegree = s.m := by
  filter_upwards [generic_direction s] with a ha
  have h : shear a s.poly = line s.poly ![0,X] ![1,a] := by
    change MvPolynomial.aeval ![X, C X + algebraMap K _ a * X] s.poly = _
    unfold line
    congr 2
    funext i
    fin_cases i <;> simp
  rw [h]
  refine le_antisymm (natDegree_line_le ..) (le_natDegree_of_ne_zero ?_)
  unfold m
  rw [coeff_line_totalDegree]
  exact (_root_.map_ne_zero _).mpr ha

end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
