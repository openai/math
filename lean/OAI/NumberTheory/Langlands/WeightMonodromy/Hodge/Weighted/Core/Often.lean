module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Start

/-!
# Availability of bands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Real _root_.Filter

namespace Core

variable {p : ℕ} [Fact p.Prime] (c : Core p)

/-- W bands with complexity-price δ and requested approximation depth Z. -/
def Often : Prop :=
  ∀ (D Z δ : ℝ), 1 ≤ D → 0 < Z → 0 < δ → ∀ N : ℕ,
    ∃ n : ℕ, N < n ∧ ∃ᶠ m in atTop, ApproxBand c.obs n (start p m) D Z δ

theorem often_of_not_separation (h : ¬ Separation c.obs Set.univ) : c.Often := by
  intro D Z δ hD hZ hδ N
  obtain ⟨n,hn,g⟩ := approxBand_exists _ h (base_one p) hD hZ hδ N
  refine ⟨n, hn, frequently_atTop.mpr fun M => ?_⟩
  obtain ⟨m,hm,good⟩ := g M
  rw [← pow_mul] at good
  exact ⟨m,hm.le,good⟩

theorem often_of_height (h : HeightCondition c.obs (primeDensityPlaces ℚ)) : c.Often := by
  intro D Z δ hD _ hδ N
  obtain ⟨E,he,A,g⟩ := h
  let B := max A 0
  have hb : 0 ≤ B := le_max_right ..
  let C := Module.finrank ℚ E * (1 + B * 2)
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, N < n ∧ C ≤ δ * n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max (N : ℝ) (C/δ))
    exact ⟨n,Nat.cast_lt.mp ((le_max_left ..).trans_lt hn),
      (div_le_iff₀' hδ).mp ((le_max_right ..).trans hn.le)⟩
  refine ⟨n, hn, Eventually.frequently ?_⟩
  filter_upwards [trim_start p hD hδ g, start_window p D,
    (tendsto_log_atTop.comp (start_top p)).eventually (eventually_ge_atTop 1)] with m hm win hz
  change 1 ≤ log (start p m) at hz
  refine ⟨E, he, hm.mono fun q hq good v hv => ?_⟩
  obtain ⟨he',hv'⟩ := good v hv
  rw [FinPlace.q_rat,hv] at hv'
  refine ⟨_, he', ?_, by rw [sub_self,norm_zero]; exact rpow_nonneg (start_pos p m).le _⟩
  have hq' : log q.val ≤ 2 * log (start p m) :=
    (win _ hq).trans_eq (by rw [log_start]; ring)
  apply le_trans _ (mul_le_mul_of_nonneg_right hn' (zero_le_one.trans hz))
  unfold C
  rw [mul_assoc]
  gcongr
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add hz (hv'.trans (mul_le_mul (le_max_left ..) hq'
    (log_nonneg ((start_ge_one ..).trans hq.1)) hb))

end Core
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
