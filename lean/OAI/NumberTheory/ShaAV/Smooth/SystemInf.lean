module

public import OAI.NumberTheory.ShaAV.Smooth.SystemUniq
public import OAI.NumberTheory.ShaAV.Inf.Eval

/-!
# Infinitesimal solution and uniqueness

A square implicit system continues to hold on infinitesimal points, by the
transfer of regular identities to these points. Thus infinitesimal points in
a regular chart are uniquely determined by parameter values and base.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.AV

open MvPolynomial

variable {X : AV} {R T : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing T] [Algebra ℂ T] [Aug T]

/-- Vanishing on the affine chart in coordinates centered at `x`. -/
def Residual (X : AV) (x : X) (f : MvPolynomial X.ι ℂ) : Prop :=
  ∀ y : X, X.coord y X.den ≠ 0 →
    f.eval (X.aff y X.den - X.aff x X.den) = 0

lemma Residual.eval_zero {x : X} {f : MvPolynomial X.ι ℂ} (hf : X.Residual x f)
    (hx : X.coord x X.den ≠ 0) : f.eval 0 = 0 := by
  simpa using hf x hx

lemma Residual.aeval_eq_zero {x : X} {f : MvPolynomial X.ι ℂ} (hf : X.Residual x f)
    (ξ : X.Inf R) (hξ : X.coord ξ.base X.den ≠ 0) :
    aeval (fun i => ξ.aff X.den i - algebraMap ℂ R (X.aff x X.den i)) f = 0 := by
  have h : ξ.eval (fun y => (shiftPol (-(X.aff x X.den)) f).eval (X.aff y X.den)) = 0 :=
    ξ.eval_eq_zero ((X.eventually_ne_zero (X.var_mem _) hξ).mono fun y hy => by
      rw [eval_shiftPol, ← sub_eq_add_neg, hf y hy])
  rw [ξ.eval_poly_aff hξ, aeval_shiftPol] at h
  simpa only [Pi.neg_apply, map_neg, ← sub_eq_add_neg] using h

namespace Params

variable (p : X.Params)

lemma eval_linPol_aff (y : X) (a : Fin X.g) :
    (p.linPol a).eval (X.aff y X.den) = p.eval y a := by
  rw [linPol_eval]
  rfl

lemma regAt_eval {x : X} (hx : X.coord x X.den ≠ 0) (a : Fin X.g) :
    X.RegAt x (fun y => p.eval y a) := by
  simp only [← p.eval_linPol_aff]
  exact PV.Inf.regAt_eval_poly (fun i => X.regAt_aff hx i) _

lemma eval_eval (ξ : X.Inf R) (hξ : X.coord ξ.base X.den ≠ 0) (a : Fin X.g) :
    ξ.eval (fun y => p.eval y a) = p.evalInf ξ a := by
  simp only [← p.eval_linPol_aff, ξ.eval_poly_aff hξ]
  simp [evalInf, linPol]

lemma evalInf_map (ξ : X.Inf R) (f : R →ₐ[ℂ] T) (a : Fin X.g) :
    p.evalInf (ξ.map f) a = f (p.evalInf ξ a) := by
  simp [evalInf]

lemma res_evalInf (ξ : X.Inf R) (a : Fin X.g) :
    Aug.res (p.evalInf ξ a) = p.eval ξ.base a := by
  simp [evalInf, eval_eq]

lemma System.residual {p : X.Params} {x : X} (S : p.System x) (i : X.ι) :
    X.Residual x (S.q i - ∑ a, C (S.A i a) * p.linPol a) := by
  intro y hy
  simp only [map_sub, S.eqn i y hy, map_sum, map_mul, eval_C, linPol_eval, Pi.sub_apply]
  exact sub_self _

lemma System.eqn_inf {p : X.Params} {x : X} (S : p.System x)
    (i : X.ι) (ξ : X.Inf R) (hξ : X.coord ξ.base X.den ≠ 0) :
    aeval (fun j => ξ.aff X.den j - algebraMap ℂ R (X.aff x X.den j)) (S.q i) =
      ∑ a, algebraMap ℂ R (S.A i a) * (p.evalInf ξ a - algebraMap ℂ R (p.eval x a)) := by
  have h := (S.residual i).aeval_eq_zero ξ hξ
  rw [map_sub, sub_eq_zero] at h
  rw [h]
  simp [linPol, mul_sub, Finset.sum_sub_distrib, evalInf, eval_eq]

theorem ext_inf {ξ η : X.Inf R} {x : X} (hx : p.Reg x)
    (hξ : ξ.base = x) (hη : η.base = x)
    (he : ∀ a, p.evalInf ξ a = p.evalInf η a) : ξ = η := by
  obtain ⟨S⟩ := nonempty_system hx
  have hnξ : X.coord ξ.base X.den ≠ 0 := hξ.symm ▸ hx.1
  have hnη : X.coord η.base X.den ≠ 0 := hη.symm ▸ hx.1
  apply ξ.ext_aff (hξ.trans hη.symm) hnξ
  rw [← sub_left_inj (a := (fun i => algebraMap ℂ R (X.aff x X.den i)))]
  refine implicit_unique S.q S.jac (by simp [hξ]) (by simp [hη]) fun i => ?_
  refine (S.eqn_inf i ξ hnξ).trans (Eq.trans ?_ (S.eqn_inf i η hnη).symm)
  simp_rw [he]

theorem IsArc.eq_arc {p : X.Params} {x : X} {ξ : X.Arc (Fin X.g)}
    (h : p.IsArc x ξ) (hx : p.Reg x) : ξ = p.arc x := by
  have hex : ∃ η, p.IsArc x η := ⟨ξ, h⟩
  rw [arc, dif_pos hex]
  exact p.ext_inf hx h.1 hex.choose_spec.1 fun a =>
    (h.2 a).trans (hex.choose_spec.2 a).symm

end Params
end SAV.AV
