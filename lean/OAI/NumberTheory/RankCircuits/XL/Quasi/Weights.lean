module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open UpperHalfPlane Filter Topology
local notation "ω" => tatePeriod

open Poch

private lemma cancel {f g : ℂ → ℂ} {a} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (eq : ∀ᶠ z in 𝓝 a, z*f z = z*g z) : f a = g a := by
  have neq : ∀ᶠ z in 𝓝[≠] a, z ≠ 0 := by
    by_cases h : a = 0
    · subst a; exact self_mem_nhdsWithin
    exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ _))
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [neq, eq.filter_mono nhdsWithin_le_nhds] with z h e
  exact mul_left_cancel₀ h e

private def slopes : LambertData where
  R q := deriv (H q)
  S q := deriv (R q)
  analytic_R hu := (H_joint hu.1 (P_ne hu.1 hu.2)).deriv
  analytic_S hu := (R_joint hu.1 (P_ne hu.1 hu.2)).deriv
  recur_R {q u} hu := by
    have ne := P_ne hu.1 hu.2
    obtain ⟨h1, h2⟩ := ne_next hu.1 ne
    refine cancel (g := fun z ↦ 1/(1-z)^2 + q * deriv (H q) (z*q))
      (H_joint hu.1 ne).deriv.slice
      ?_ ?_
    · apply AnalyticAt.add
      · apply AnalyticAt.div (by fun_prop) (by fun_prop); exact pow_ne_zero _ h1
      · exact analyticAt_const.mul ((H_joint hu.1 h2).deriv.slice.comp
          (f := fun z => z*q) (by fun_prop))
    filter_upwards [(P_joint hu.1 u).slice.continuousAt.eventually_ne ne] with z hz
    calc
      _ = _ := R_rec hu.1 hz
      _ = _ := by rw [r, R]; ring
  recur_S {q u} hu := by
    have ne := P_ne hu.1 hu.2
    obtain ⟨h1, h2⟩ := ne_next hu.1 ne
    refine cancel (g := fun z ↦ (1+z)/(1-z)^3 + q * deriv (R q) (z*q))
      (R_joint hu.1 ne).deriv.slice
      ?_ ?_
    · apply AnalyticAt.add
      · apply AnalyticAt.div (by fun_prop) (by fun_prop); exact pow_ne_zero _ h1
      · exact analyticAt_const.mul ((R_joint hu.1 h2).deriv.slice.comp
          (f := fun z => z*q) (by fun_prop))
    filter_upwards [(P_joint hu.1 u).slice.continuousAt.eventually_ne ne] with z hz
    calc
      _ = _ := S_rec hu.1 hz
      _ = _ := by rw [s, S]; ring

theorem weighted : Weighted where
  analytic_X h := (X_joint h).ana.div_const
  analytic_Y h := (Y_joint h).ana.div_const
  lambert := by
    refine ⟨slopes, ?_⟩
    intro τ t q u v hq hu e huv hv
    change ex τ = q at hq
    change ex t = u at hu
    subst hq; subst hu
    have eh : v = ex (τ-t) := by rw [ex_sub, eq_div_iff (ex_ne _), mul_comm, e]
    subst v
    have h : t ∉ lat τ := by
      rw [← theta_zero_iff]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (ex_ne _) (P_ne huv.1 huv.2))
        (P_ne hv.1 hv.2)) (theta_den τ)
    refine ⟨h, ?_, ?_⟩
    · rw [weierX, X_formula h, eta_diag, div_eq_iff (pow_ne_zero _ tatePeriod_ne_zero)]
      simp only [R, LambertData.X, slopes]
      ring
    · rw [weierY, Y_formula h, mul_div_cancel_left₀ _ (pow_ne_zero _ tatePeriod_ne_zero)]
      rfl

end OAI.NumberTheory.RankCircuits.XL.Quasi
