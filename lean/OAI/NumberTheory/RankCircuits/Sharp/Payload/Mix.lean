module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Residue
public import OAI.NumberTheory.RankCircuits.Sharp.Half

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


variable [NumberField K]

open scoped Topology Classical

lemma pulse (v : Row K) :
    ∃ h : ℕ → K, (∀ n, Half (h n)) ∧ ∀ σ : Arch K,
      Tendsto (fun n => σ (h n)) atTop (𝓝 (if row σ = v then 1 else 0)) := by
  let target (n : ℕ) (σ) := if row σ = v then (2:ℝ)^n else 0
  let y (n : ℕ) : 𝓞 K := HR.approx (target n)
  refine ⟨fun n => y n / (2:K)^n, fun n => ⟨n, y n, mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))⟩, ?_⟩
  intro σ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℝ) by norm_num)).const_div_atTop (HR.rad K))
  intro n
  let z : 𝓞 K := if row σ = v then 1 else 0
  have bound (τ : Arch K) (ht : row τ = row σ) :
      |har τ (y n - 2^n*z)| ≤ HR.rad K := by
    have e : (2:ℝ)^n * har τ z = target n τ := by
      dsimp [z, target]
      rw [ht]
      split <;> simp [har_def, hart_def]
    rw [map_sub, har_pow, e]
    exact HR.approx_close _ _
  have h := norm_le_har (bound σ rfl) (bound _ (row_star _))
  have e : σ z = if row σ = v then 1 else 0 := by
    unfold z
    split <;> simp
  rw [← e, map_div₀, map_pow, map_ofNat, div_sub' (pow_ne_zero _ (by norm_num)), norm_div,
    norm_pow, Complex.norm_ofNat]
  gcongr
  change ‖σ ((y n : K) - 2^n*z)‖ ≤ _ at h
  simpa [map_ofNat] using h

lemma partition :
    ∃ h : ℕ → Row K → K, (∀ n, ∑ v, h n v = 1) ∧ (∀ n v, Half (h n v)) ∧
      ∀ (σ : Arch K) v, Tendsto (fun n => σ (h n v)) atTop (𝓝 (if row σ = v then 1 else 0)) := by
  choose p hp ht using (pulse (K := K))
  obtain ⟨r⟩ := (inferInstance : Nonempty (Row K))
  let fixup n := 1 - ∑ v, p v n
  have hfix n : Half (fixup n) := Half.one.sub (Half.sum (fun v _ => hp v n))
  refine ⟨fun n v => p v n + if v = r then fixup n else 0, fun n => ?_, fun n v => ?_, ?_⟩
  · simp [Finset.sum_add_distrib, fixup]
  · apply (hp v n).add
    split
    · exact hfix n
    · exact Half.zero
  intro σ v
  have hlim : Tendsto (fun n => σ (fixup n)) atTop (𝓝 0) := by
    simpa [fixup] using
      (tendsto_finsetSum Finset.univ (fun v _ => ht v σ)).const_sub 1
  by_cases hv : v = r
  · simpa [hv] using (ht v σ).add hlim
  · simpa [hv] using ht v σ

/-- Mix rows with arbitrarily small leakage on any finite set of signals, and
dyadic denominators. The weights sum to 1 (e.g., constant signals pass through
exactly). -/
lemma mix {I : Type} [Finite I] (x : I → Row K → K)
    (hx : ∀ i v, Half (x i v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Row K → K, ∑ v, h v = 1 ∧
      (∀ i (σ : Arch K), ‖σ (∑ v, h v * x i v)‖ ≤ ‖σ (x i (row σ))‖ + ε) ∧
      ∀ᶠ k : ℕ in atTop, ∀ i, ∃ y : 𝓞 K, 2^k * (∑ v, h v * x i v) = (y : K) := by
  obtain ⟨h, sum, half, ht⟩ := partition (K := K)
  have good : ∀ᶠ n in atTop, ∀ i (σ : Arch K),
      ‖σ (∑ v, h n v * x i v)‖ ≤ ‖σ (x i (row σ))‖ + ε := by
    refine eventually_all.mpr (fun i => eventually_all.mpr fun σ => ?_)
    have hl : Tendsto (fun n => σ (∑ v, h n v * x i v)) atTop (𝓝 (σ (x i (row σ)))) := by
      simpa using tendsto_finsetSum Finset.univ (fun v _ => (ht σ v).mul_const (σ (x i v)))
    exact hl.norm.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨n, hn⟩ := good.exists
  exact ⟨h n, sum n, hn, eventually_all.mpr fun i =>
    (Half.sum (fun v _ => (half n v).mul (hx i v))).eventually⟩

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
