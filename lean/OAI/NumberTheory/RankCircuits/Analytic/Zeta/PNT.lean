module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Psi

/-! Prime number theorem. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open PNT Filter Real DirSeries
open scoped Topology

lemma primes_card (t : ℝ) : ((primesLE t).card : ℝ) ≤ exp t := by
  have h : (primesLE t).card ≤ (Finset.Ioc 0 ⌊exp t⌋₊).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro p hp
    apply Finset.mem_Ioc.mpr
    exact ⟨p.property.pos, Nat.le_floor ((log_le_iff_le_exp
      (by exact_mod_cast p.property.pos)).mp (mem_primesLE.mp hp))⟩
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (exp_pos t).le)

variable (K : Type*) [Field K]

def single (t : ℝ) := ∑ p ∈ primesLE t, von K (p,1)

lemma single_rat (t : ℝ) : single ℚ t = W t := by
  simp [single, von, coeff_rat, PP.p, W_eq_sum]

lemma single_sum (t : ℝ) :
    single K t = ∑ q ∈ through t with q.k = 1, von K q := by
  refine Finset.sum_bij (fun p _ ↦ (p,1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · simp [PP.y, PP.k, PP.p]
  · simp
  · rintro ⟨p,n⟩ h
    simp [PP.y, PP.k, PP.p] at h
    obtain rfl : n = 1 := h.2
    exact ⟨p, by simpa using h.1, rfl⟩

variable [NumberField K] [IsGalois ℚ K]

lemma von_sum_one {t : ℝ} (ht : 0 ≤ t) (p : Nat.Primes) (S : Finset PP)
    (h : ∀ q ∈ S, q.p = p ∧ q.y ≤ t) :
    ∑ q ∈ S, von K q ≤ d K * t := by
  have hp := logp_pos p
  have hc : S.card ≤ (Finset.Ioc 0 ⌊t/logp p⌋₊).card := by
    refine Finset.card_le_card_of_injOn PP.k ?_ ?_
    · intro q hq
      obtain ⟨rfl,hq'⟩ := h q hq
      exact Finset.mem_Ioc.mpr ⟨q.k_pos, Nat.le_floor ((le_div_iff₀ hp).mpr hq')⟩
    · exact fun q hq r hr e ↦ Prod.ext ((h q hq).1.trans (h r hr).1.symm) (Subtype.ext e)
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  have hn := (le_div_iff₀ hp).mp ((Nat.cast_le.mpr hc).trans
    (Nat.floor_le (div_nonneg ht hp.le)))
  refine (Finset.sum_le_card_nsmul _ _ (d K * logp p) (fun q hq ↦ ?_)).trans ?_
  · rw [von, (h q hq).1]
    exact mul_le_mul_of_nonneg_right (coeff_le K q) hp.le
  · rw [nsmul_eq_mul]
    cash [d_pos K]

lemma higher {t : ℝ} (ht : 0 ≤ t) : |psi K t - single K t| ≤ exp (t/2) * (d K * t) := by
  rw [psi, single_sum, ← Finset.sum_filter_add_sum_filter_not (through t) (fun q ↦ q.k = 1),
    add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ von_nonneg ..))]
  have hp : ∀ q ∈ (through t).filter (fun q ↦ ¬q.k = 1), q.p ∈ primesLE (t/2) := by
    simp only [Finset.mem_filter, mem_through, mem_primesLE]
    rintro q ⟨hq,hk⟩
    cash [q.k_pos, logp_pos q.p] unfold [PP.y]
  rw [← Finset.sum_fiberwise_of_maps_to hp]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun p _ ↦ von_sum_one K ht p _ ?_)).trans ?_
  · simp; aesop
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (primes_card _) (mul_nonneg (d_pos K).le ht)

lemma prime_limit : Tendsto (fun t ↦ exp (-t)*single K t) atTop (𝓝 1) := by
  refine (psi_limit K).congr_dist ?_
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_div_const (show (0:ℝ) < 2 by norm_num))).const_mul (2*d K)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_ ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (higher K ht) (exp_pos _).le).trans ?_
  simp only [Function.comp_apply, id_eq, pow_one]
  rw [← mul_assoc, ← exp_add, show -t + t/2 = -(t/2) by cash]
  cash

attribute [local instance] ratGal

theorem basic : PNT.Basic := by
  rw [PNT.Basic, Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards with t ht
    exact (exp_pos _).ne' ht |>.elim)]
  have h := (prime_limit ℚ).sub_const 1
  rw [sub_self] at h
  refine h.congr (fun t ↦ ?_)
  rw [single_rat, exp_neg]
  cash [exp_pos t]

theorem effective (rh : RH ℚ) : PNT.Effective := by
  obtain ⟨C,hC,h⟩ := psi_effective ℚ rh
  refine ⟨C+1, by positivity, fun t ht ↦ ?_⟩
  have he := higher ℚ ht
  rw [d_rat, single_rat] at he
  cash [h t ht, exp_pos (t/2), (1+t)^2]

end OAI.NumberTheory.RankCircuits.Zeta
