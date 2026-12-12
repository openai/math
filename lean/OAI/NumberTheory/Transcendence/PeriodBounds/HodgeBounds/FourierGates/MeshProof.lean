module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Mesh

/-!
# Two-scale mesh proof
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open Filter Topology

private lemma round_exists {x : ℝ} (hx : 1 ≤ x) :
    ∃ j : ℕ, Round x (2 ^ j) ∧ (↑(2 ^ j : ℕ) : ℝ) ≤ 2 * x := by
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  rcases lo.eq_or_lt with rfl | hj
  · refine ⟨j, ⟨by simp, ⟨_, rfl⟩, ?_⟩, ?_⟩
    · intro k hk
      exact_mod_cast hk
    · push_cast
      linarith [show (0:ℝ) ≤ 2^j by positivity]
  · refine ⟨j+1, ⟨by simpa using hi.le, ⟨_, rfl⟩, ?_⟩, ?_⟩
    · intro k hk
      push_cast at hk
      exact pow_le_pow_right₀ (by norm_num)
        ((pow_lt_pow_iff_right₀ (by norm_num)).mp (hj.trans_le hk))
    · push_cast
      rw [pow_succ']
      gcongr

-- Extracted with threshold for reuse in QuoinBudget.
lemma pick_when {k S R H θ : ℝ} (hk : 0 < k) (hS : 0 < S)
    (hR : 0 < R) (hH : 0 < H) (hθ : 0 < θ) (h : 1 < H * k / (2 * θ * S))
    {t : ℝ} (ht : 0 < t) (ht' : t < θ*R/k) :
    ∃ P m : ℕ, Pick k S R H θ t P m := by
  have warm : 1 ≤ θ*R/(t*k) := by
    rw [one_le_div (by positivity)]
    exact (lt_div_iff₀ hk).mp ht' |>.le
  have past : 2 * (θ*R/(t*k)) < H*R/(t*S) := calc
    _ = 2 * (θ*R/(t*k)) * 1 := by ring
    _ < 2 * (θ*R/(t*k)) * (H*k/(2*θ*S)) := by gcongr
    _ = _ := by field_simp
  obtain ⟨a, ha, am⟩ := round_exists warm
  obtain ⟨b, hb, bm⟩ := round_exists (by linarith only [past, warm] : 1 ≤ H*R/(t*S))
  have hab : a < b := by
    rw [← pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)]
    exact_mod_cast am.trans_lt (past.trans_le hb.1)
  let P := 2 ^ (b-a)
  have hP : P * 2 ^ a = 2 ^ b := Nat.pow_sub_mul_pow 2 hab.le
  have hP' : (P : ℝ) * ↑(2 ^ a : ℕ) = ↑(2 ^ b : ℕ) := by rw [← Nat.cast_mul, hP]
  refine ⟨P, 2^a, ⟨hP'.symm ▸ hb.1, hP'.trans_le bm, ha.1, am, ?_, ?_⟩, hP.symm ▸ hb, ha, ?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ↑(2^a:ℕ))
    rw [hP']
    exact (mul_le_mul_of_nonneg_left am (by positivity)).trans
      ((show _ = H*R/(t*S) by field_simp).trans_le hb.1)
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ↑(2^a:ℕ))
    rw [hP']
    refine bm.trans ?_
    convert mul_le_mul_of_nonneg_left ha.1
      (by positivity : 0 ≤ 2 * H * k / (θ * S)) using 1
    field_simp
  · exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))

lemma pick_exists {k S R H θ : ℝ} (hk : 0 < k) (hS : 0 < S)
    (hR : 0 < R) (hH : 0 < H) (hθ : 0 < θ) (h : 1 < H * k / (2 * θ * S)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ P m : ℕ, Pick k S R H θ t P m := by
  filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds
    (by positivity : 0 < θ*R/k)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  change 0 < t at ht
  exact pick_when hk hS hR hH hθ h ht ht'

/-- Uniform two-scale separation. -/
lemma separate (M : ℝ) {b : ℝ} (hb : b < 1) :
    ∀ᶠ k : ℝ in atTop, ∀ β ≤ b, M * k ^ β < k := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hb)).eventually (eventually_gt_atTop M)] with k hk h β hβ
  have hk' : 0 < k := zero_lt_one.trans_le hk
  rw [← lt_div_iff₀ (by positivity)]
  have h' := lt_of_lt_of_le h (Real.rpow_le_rpow_of_exponent_le hk (sub_le_sub_left hβ 1))
  rwa [Real.rpow_sub hk', Real.rpow_one] at h'

theorem meshClaim : MeshClaim := by
  intro H θ b M hH hθ hb
  filter_upwards [eventually_gt_atTop (0:ℝ),
    separate (max M 1 * 2 * θ / H) hb] with k hk h β hβ R hR
  have cut : max M 1 < H * k / (2 * θ * k ^ β) := by
    specialize h _ hβ
    field_simp at h ⊢
    exact h
  have hp := pick_exists hk (by positivity) hR hH hθ ((le_max_right _ _).trans_lt cut)
  refine ⟨hp.mono ?_, ?_⟩
  · rintro t ⟨P,m,e⟩
    exact ⟨P, m, (le_max_left _ _).trans (cut.le.trans e.small), e⟩
  intro ι u t ht
  have e : ∀ᶠ i in u,
      ∃ P ∈ Set.Iic ⌊2 * H * k / (θ * k ^ β)⌋₊,
      ∃ m : ℕ+, Pick k (k ^ β) R H θ (t i) P m := by
    filter_upwards [ht.eventually hp] with i hi
    obtain ⟨P,m,g⟩ := hi
    obtain ⟨a,rfl⟩ := g.round.2.1
    exact ⟨P, Nat.le_floor g.large, ⟨_, by positivity⟩, g⟩
  obtain ⟨P,-,e⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic _)).mp e
  obtain ⟨m,hm⟩ := e.choice
  obtain ⟨i,hi⟩ := hm.exists
  have hp : max M 1 ≤ (P:ℝ) := cut.le.trans hi.small
  rw [max_le_iff] at hp
  refine ⟨P, fun i => m i, ⟨?_⟩, fun i => ⟨(m i).property.ne'⟩, hp.1, hm⟩
  exact_mod_cast (zero_lt_one.trans_le hp.2).ne'

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
