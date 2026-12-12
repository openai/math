module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta

/-! # Weights and Lambert sums: assemble the analytic results -/

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Poch

private lemma step {f : ℂ → ℂ} {a q : ℂ} (h : AnalyticAt ℂ f (a*q)) :
    HasDerivAt (fun x => f (x*q)) (q * deriv f (a*q)) a := by
  rw [mul_comm]
  exact h.differentiableAt.hasDerivAt.comp (h := fun x => x*q) a
    (by simpa using (hasDerivAt_id' a).mul_const q)

private def lambertSums : LambertData where
  R q := deriv (H q)
  S q := deriv (R q)
  analytic_R h := (H_joint h.1 (P_ne h.1 h.2)).deriv
  analytic_S h := (R_joint h.1 (P_ne h.1 h.2)).deriv
  recur_R {q a} h := by
    have ha := P_ne h.1 h.2
    obtain ⟨hna,hn⟩ := ne_next h.1 ha
    have d := (((hasDerivAt_id' a).div ((hasDerivAt_id' a).const_sub 1) hna).add
      (step (H_joint h.1 hn).slice))
    have e : H q =ᶠ[𝓝 a] fun t => t / (1-t) + H q (t*q) :=
      ((P_joint h.1 a).slice.continuousAt.eventually_ne ha).mono (fun _ => H_rec h.1)
    rw [(d.congr_of_eventuallyEq e).deriv]
    ring
  recur_S {q a} h := by
    have ha := P_ne h.1 h.2
    obtain ⟨hna,hn⟩ := ne_next h.1 ha
    have d := (((hasDerivAt_id' a).div (((hasDerivAt_id' a).const_sub 1).pow 2)
      (pow_ne_zero _ hna)).add (step (R_joint h.1 hn).slice))
    have e : R q =ᶠ[𝓝 a] fun t => r t + R q (t*q) :=
      ((P_joint h.1 a).slice.continuousAt.eventually_ne ha).mono (fun _ => R_rec h.1)
    rw [(d.congr_of_eventuallyEq e).deriv]
    norm_num
    field_simp
    ring

public theorem Weighted.assemblyStep : Weighted where
  analytic_X ht := (X_joint ht).ana.div analyticAt_const (pow_ne_zero _ tatePeriod_ne_zero)
  analytic_Y ht := (Y_joint ht).ana.div analyticAt_const (pow_ne_zero _ tatePeriod_ne_zero)
  lambert := by
    refine ⟨lambertSums, ?_⟩
    intro τ t q u v eq eu ev hu hv
    change ex τ = q at eq
    change ex t = u at eu
    subst eq eu
    obtain rfl : v = ex (τ-t) := by rw [ex_sub, eq_div_iff (ex_ne t), mul_comm]; exact ev
    have ht : t ∉ lat τ := by
      apply (theta_zero_iff _ _).not.mp
      exact div_ne_zero (mul_ne_zero
        (mul_ne_zero (ex_ne _) (P_ne hu.1 hu.2)) (P_ne hv.1 hv.2)) (theta_den τ)
    refine ⟨ht, ?_, ?_⟩
    · rw [weierX, X_formula ht, eta_diag]
      dsimp [R, LambertData.X, lambertSums]
      field_simp
      ring
    · rw [weierY, Y_formula ht, mul_div_cancel_left₀ _ (pow_ne_zero _ tatePeriod_ne_zero)]
      rfl

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
