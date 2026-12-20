module

public import OAI.NumberTheory.ShaAV.MX.Path.Add
public import OAI.NumberTheory.ShaAV.Smooth.Arc
import OAI.NumberTheory.ShaAV.Smooth.SystemInf
import OAI.NumberTheory.ShaAV.Smooth.VelocityArc
import OAI.NumberTheory.ShaAV.Smooth.VelocityGroup

/-!
# Centered arcs in parameters
-/

public section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace SAV.AV.Params

variable {X : AV} (p : X.Params) {σ τ : Type}
variable {y z : X.Arc σ}

lemma cc_center (hy : y.base = 0) (i) :
    constantCoeff (p.evalInf y i) = 0 := by
  rw [← Aug.res_series, res_evalInf, hy, eval_zero]
  rfl

lemma hs_center (hy : y.base = 0) : HasSubst (p.evalInf y) :=
  hasSubst_of_constantCoeff_zero (p.cc_center hy)

lemma ext_center (hy : y.base = 0) (hz : z.base = 0)
    (h : ∀ i, p.evalInf y i = p.evalInf z i) : y = z :=
  p.ext_inf p.reg_zero hy hz h

lemma evalInf_subst (y : X.Arc σ) {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a) (i) :
    p.evalInf (y.subst a) i = subst a (p.evalInf y i) := by
  rw [PV.Inf.subst_eq_map _ ha, evalInf_map, substAlgHom_apply]

lemma evalInf_rename [Finite σ] (y : X.Arc σ) (f : σ → τ) (i) :
    p.evalInf (y.rename f) i = rename f (p.evalInf y i) :=
  p.evalInf_map y (rename f) i

lemma arc_center [SmoothKit] (hy : y.base = 0) :
    (p.arc 0).subst (p.evalInf y) = y := by
  refine p.ext_center (by simp) hy fun i => ?_
  have h := p.hs_center hy
  rw [evalInf_subst _ _ h, evalInf_arc_zero, subst_X h]

lemma adm_evalInf [AdmKit] {K : Amb} [NumberField K] [Finite σ] (hp : p.Defined K)
    (hy : y.Adm K) (i) : Adm K (p.evalInf y i) := by
  simp only [evalInf, MvPowerSeries.algebraMap_apply]
  exact Adm.sum fun j _ => (Adm.C (hp i j)).mul (hy.aff _ _)

lemma lin_center_add (hy : y.base = 0) (hz : z.base = 0) (i j) :
    coeff (Finsupp.single j 1) (p.evalInf (y+z) i) =
      coeff (Finsupp.single j 1) (p.evalInf y i) +
        coeff (Finsupp.single j 1) (p.evalInf z i) := by
  rw [← p.lin_velocity _ (by simp [hy, hz]), ← p.lin_velocity _ hy, ← p.lin_velocity _ hz,
    PV.Inf.velocity_add hy hz, Pi.add_apply, map_add, Pi.add_apply]

lemma lin_center_zero (i : Fin X.g) (j : σ) :
    coeff (Finsupp.single j 1) (p.evalInf (0 : X.Arc σ) i) = 0 := by
  rw [← p.lin_velocity _ (by simp), PV.Inf.velocity_zero, Pi.zero_apply, map_zero, Pi.zero_apply]

end SAV.AV.Params
