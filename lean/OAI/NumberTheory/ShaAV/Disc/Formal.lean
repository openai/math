module

public import OAI.NumberTheory.ShaAV.MX.Path.Formal
public import OAI.NumberTheory.ShaAV.Smooth.SystemInf

/-!
# Formal expression for an arc

In the square system for the parameters, at an arc the equations take
the form
`Q(Δ(T)) = L(T)`,
where Δ is displacement in affine coordinates, and L is linear.
Thus Δ has an explicit expression in terms of the formal inverse of Q.
-/

@[expose] public section
noncomputable section

open MvPowerSeries

namespace SAV.AV.Params

variable {X : AV}

section

variable (p : X.Params) (x : X)

/-- Displacement series. -/
def disp (j : X.ι) : MvPowerSeries (Fin X.g) ℂ :=
  (p.arc x).aff X.den j - C (X.aff x X.den j)

lemma arc_aff_eq (j : X.ι) :
    (p.arc x).aff X.den j = p.disp x j + C (X.aff x X.den j) := by
  rw [disp, sub_add_cancel]

lemma arc_aff_cc (j : X.ι) :
    constantCoeff ((p.arc x).aff X.den j) = X.aff x X.den j := by
  rw [← Aug.res_series, PV.Inf.aff, map_mul, Aug.res_inverse,
    PV.Inf.reduce, PV.Inf.reduce, arc_base, PV.aff, div_eq_mul_inv]

lemma disp_cc (j : X.ι) : constantCoeff (p.disp x j) = 0 := by
  simp [disp, arc_aff_cc]

end

namespace System

variable {p : X.Params} {x : X} (s : p.System x)

def Q (j : X.ι) : MvPowerSeries X.ι ℂ := ↑(s.q j)

def L (j : X.ι) : MvPowerSeries (Fin X.g) ℂ :=
  ∑ a, C (s.A j a) * MvPowerSeries.X a

lemma unipotent_Q : Unipotent s.Q where
  cc i := by
    have h := s.eval_zero i
    rw [MvPolynomial.eval_zero] at h
    exact h
  lin i j := by
    rw [Q, MvPolynomial.coeff_coe, s.coeff_linear, coeff_index_single_X]
    simp [eq_comm]

lemma L_cc (j : X.ι) : constantCoeff (s.L j) = 0 := by simp [L]

lemma disp_eq [SmoothKit] (hx : p.Reg x) (j : X.ι) :
    p.disp x j = subst s.L (revert s.Q j) := by
  have h (i : X.ι) : subst (p.disp x) (s.Q i) = s.L i := by
    have he := s.eqn_inf i (p.arc x) (by simpa using hx.1)
    rw [Q, subst_coe]
    unfold disp
    simpa [L, p.evalInf_arc hx, MvPowerSeries.algebraMap_apply] using he
  have hs := hasSubst_of_constantCoeff_zero (p.disp_cc x)
  have z := subst_comp_subst_apply s.unipotent_Q.hasSubst hs (revert s.Q j)
  rwa [s.unipotent_Q.subst_revert_right, subst_X hs, funext h] at z

end System
end SAV.AV.Params
