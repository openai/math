module
public import OAI.NumberTheory.RankCircuits.EC.Coord

/-!
# Theta addition and homogeneous coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (T : Theta)

lemma add_sigma' {u v} (hu : pr u ≠ 0) (hv : pr v ≠ 0) :
    T.sigma (u+v) * T.sigma (u-v) =
      T.sigma u ^ 2 * T.sigma v ^ 2 * (T.x (pr v) - T.x (pr u)) := by
  have hx := (T.coord_lat _).not.mpr hu
  have hy := (T.coord_lat _).not.mpr hv
  rw [x_coord,x_coord,←sub_div,←Kron.prod_neg hx hy,kron,kron,
    show -T.coord u+T.coord v= -(T.coord u-T.coord v) by abel,
    theta_neg,theta_neg,neg_mul,neg_div_neg_eq]
  simp only [sigma,map_add,map_sub,expand_bichar]
  show _ = _
  mon_eq [theta_ne hx,theta_ne hy,T.sne]

open Classical in
/-- Numerator of x. -/
def X (u : Z) : ℂ := if pr u = 0 then 1 else T.sigma u ^ 2 * T.x (pr u)

lemma X_of_ne {u} (hu : pr u ≠ 0) : T.X u = T.sigma u ^ 2 * T.x (pr u) := ite_eq_right hu
lemma X_period {u} (hu : pr u = 0) : T.X u = 1 := ite_eq_left hu

@[simp] lemma X_zero : T.X 0 = 1 := T.X_period (map_zero _)
@[simp] lemma X_neg (u) : T.X (-u) = T.X u := by
  classical
  simp [X]

lemma X_cover (u) : T.sigma u ≠ 0 ∨ T.X u ≠ 0 := by
  by_cases h : pr u = 0
  · exact .inr (by rw [T.X_period h]; exact one_ne_zero)
  · simp [h]

private lemma add_period_right {l} (hl : pr l = 0) (u) :
    T.sigma (u+l) * T.sigma (u-l) = T.sigma u ^ 2 := by
  rw [add_comm,sub_eq_add_neg,add_comm u,T.sigma_period hl,T.sigma_period (by simp [hl]),
    mult,mult,eps_neg,phase.neg_left]
  conv => rhs; rw [← one_mul (_^2),← eps_sq hl]
  mon_eq

lemma add_sigma (u v) :
    T.sigma (u+v) * T.sigma (u-v) =
      T.sigma u ^ 2 * T.X v - T.X u * T.sigma v ^ 2 := by
  by_cases hv : pr v = 0
  · rw [T.add_period_right hv,T.X_period hv,(T.sigma_eq_zero _).mpr hv]; ring
  by_cases hu : pr u = 0
  · rw [add_comm,←neg_sub v u,sigma_neg,mul_neg,T.add_period_right hu,
      T.X_period hu,(T.sigma_eq_zero _).mpr hu]; ring
  rw [T.add_sigma' hu hv,T.X_of_ne hu,T.X_of_ne hv]
  ring

lemma psi_pair (u v) :
    T.psi v u * T.psi (-v) u = T.sigma (u+v) * T.sigma (u-v) := by
  rw [psi,psi,phase.neg_left,mul_mul_mul_comm,mul_inv_cancel₀ (phase.ne_zero _ _),
    mul_one,sub_eq_add_neg]

lemma sec_X : T.Sec 2 0 T.X := by
  obtain ⟨v,hv⟩ := (generic_ne 0).exists
  have a : T.Sec 2 0 (fun u ↦ T.sigma u ^ 2) := by simpa using T.sec_sigma.pow 2
  refine ((((a.mul_const (T.X v)).sub
    (((T.sec_psi v).mul (T.sec_psi (-v))).adjust rfl (add_neg_cancel _))).div_const
      (T.sigma v ^ 2)).congr fun u ↦ ?_)
  rw [T.psi_pair, T.add_sigma, sub_sub_cancel,
      mul_div_cancel_right₀ _ (by simp [hv])]

/-- Local shorthand. -/
abbrev S (u : Z) := T.trace 1 0 T.sigma u

lemma add_local {u v} (t) (hu : pr (u+T.chart.symm t) ≠ 0) (hv : pr v ≠ 0) :
    T.S (u+v) t * T.S (u-v) t =
      T.S u t ^ 2 * T.sigma v ^ 2 * (T.x (pr v) - T.x (pr (u+T.chart.symm t))) := by
  unfold S trace
  rw [add_right_comm, show u-v+T.chart.symm t = u+T.chart.symm t-v by abel,
    div_mul_div_comm, T.add_sigma' hu hv]
  simp only [changeAt,expand_bichar]
  show _ = _
  mon_eq

open Filter Topology

lemma eventually_inc_ne {u} (hu : pr u ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), pr (u+T.chart.symm t) ≠ 0 :=
  ((continuous_pr.tendsto u).comp (T.tendsto_inc u)).eventually_ne hu

lemma deriv_S (u) : HasDerivAt (T.S u) (T.diff 1 0 T.sigma u) 0 :=
  (T.sec_sigma.hol u).ana.differentiableAt.hasDerivAt

lemma sigma_double (u) : T.sigma (u+u) = -2 * T.y (pr u) * T.sigma u ^ 4 := by
  rcases eq_or_ne (pr u) 0 with h|h
  · simp [h]
  have a := (T.deriv_S (u+u)).mul T.deriv_trace_sigma_zero
  have b := (((T.deriv_S u).pow 2).mul_const (T.sigma u ^ 2)).mul
    ((T.deriv_x h).const_sub (T.x (pr u)))
  have e := a.unique (b.congr_of_eventuallyEq (by
    filter_upwards [T.eventually_inc_ne h] with t ht
    simpa only [sub_self] using! T.add_local t ht h))
  simp [S] at e
  rw [e]; ring

lemma S_double (u t) : T.S (u+u) (t+t) =
    -2 * T.y (pr (u+T.chart.symm t)) * T.S u t ^ 4 := by
  unfold S trace
  rw [map_add,add_add_add_comm,sigma_double]
  simp only [changeAt,expand_bichar]
  show _ = _
  mon_eq

lemma eps_double {u} (hu : pr u ≠ 0) (h : pr u + pr u = 0) :
    eps (u+u) = -(3*T.x (pr u)^2 + T.A) * T.sigma u ^ 4 := by
  have a := (T.deriv_trace_sigma_period (l := u+u) (by rwa [map_add])).comp_of_eq 0
    ((hasDerivAt_id' (0:ℂ)).add (hasDerivAt_id' 0)) (zero_add _).symm
  have b := ((T.deriv_y hu).const_mul (-2)).mul ((T.deriv_S u).pow 4)
  have e := a.unique (b.congr_of_eventuallyEq (.of_forall fun t ↦ T.S_double u t))
  simp [S,(T.y_eq_zero _).mpr h] at e
  linear_combination e / 2

open Classical in
def Y (u : Z) : ℂ := if pr u = 0 then -eps u else T.sigma u ^ 3 * T.y (pr u)

lemma Y_period {u} (hu : pr u = 0) : T.Y u = -eps u := ite_eq_left hu
lemma Y_of_ne {u} (hu : pr u ≠ 0) : T.Y u = T.sigma u ^ 3 * T.y (pr u) := ite_eq_right hu

@[simp] lemma Y_zero : T.Y 0 = -1 := by rw [T.Y_period (map_zero _),eps_zero]

@[simp] lemma Y_neg (u) : T.Y (-u) = T.Y u := by
  classical
  simp [Y, (by decide : Odd (3:ℕ)).neg_pow]

lemma sec_Y : T.Sec 3 0 T.Y := by
  have hp := T.sec_sigma.pull 2
  obtain ⟨v,hv,e⟩ := hp.divide_psi (a := 0) (by simp)
  simp only [psi_zero_left] at e
  norm_num at hv
  have ev : v 0 = 2 := by
    have a := (T.deriv_trace_sigma_zero).mul (hv.hol 0).ana.differentiableAt.hasDerivAt
    have b := T.deriv_trace_sigma_zero.comp_of_eq 0
      ((hasDerivAt_id' (0:ℂ)).add (hasDerivAt_id' 0)) (zero_add _).symm
    have he := T.trace_pull 1 0 T.sigma 2 0
    rw [funext e,smul_zero] at he
    norm_num at he
    have hmul := T.trace_mul 1 3 0 0 T.sigma v 0
    norm_num at hmul

    simp only [two_mul] at he
    have eq := a.unique (b.congr_of_eventuallyEq (.of_forall
      (fun t ↦ congrFun (hmul.symm.trans he) t)))
    norm_num at eq
    exact eq
  refine (hv.div_const (-2)).congr fun u ↦ ?_
  rcases eq_or_ne (pr u) 0 with h|h
  · have a := hv.per h 0
    rw [add_zero,ev,mult_zero_right] at a
    rw [a,T.Y_period h]
    change eps u ^ (3:ℕ) * _ / _ = _
    linear_combination -eps u * eps_sq h
  · apply mul_left_cancel₀ (show T.sigma u ≠ 0 by simpa)
    rw [←mul_div_assoc,←e,two_smul,sigma_double,T.Y_of_ne h]; ring

lemma homogeneous (u) :
    T.Y u ^ 2 = T.X u ^ 3 + T.A * T.X u * T.sigma u ^ 4 + T.B * T.sigma u ^ 6 := by
  rcases eq_or_ne (pr u) 0 with h|h
  · simp [T.Y_period h,T.X_period h,(T.sigma_eq_zero _).mpr h,eps_sq h]
  · rw [T.Y_of_ne h,T.X_of_ne h,mul_pow,T.y_sq h]; ring

end Theta
end OAI.NumberTheory.RankCircuits.EC
