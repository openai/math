module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Cost
public import OAI.NumberTheory.Langlands.Tensor.Modular.Bits

/-! Negative cost implies arch/denominator precision. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

open Modular

variable {K α : Type} [Field K] [NumberField K]

theorem integral_iff {x : K} :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.toPlace.abv x ≤ 1 := by
  constructor
  · exact fun hx v => v.abv_int_le_one ⟨x,hx⟩
  · intro h
    obtain ⟨a,ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x
      (fun v : FinPlace K => (v.abv_le_one_iff x).mp (h v))
    rw [← ha]; exact a.2

theorem size (v : Place K) (c : ℝ) : v.tariff.size c = Real.exp c := by
  simp [Tariff.size, mass]

private theorem exp_le {c : ℝ} (h : c ≤ 0) : Real.exp c ≤ (2:ℝ)^c := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  nlinarith

variable {S : Stage K} {t : α → K} {c : ℝ}

theorem Cost.energy [Fintype α] (h : Cost S .inf t c) (hc : c ≤ 0)
    (σ : K →+* ℂ) :
    ∑ a, ‖σ (t a)‖^2 ≤ ((2:ℝ)^c)^2 := by
  let w := InfinitePlace.mk σ
  have k := h (.infinite w) rfl
  rw [ite_eq_left (S.arch w), Tariff.vec_le_iff, size] at k
  replace k := k.trans (exp_le hc)
  change Tariff.euclidean (w.embedding ∘ t) ≤ _ at k
  rw [Tariff.euclidean,finsum_eq_sum_of_fintype,Real.sqrt_le_iff] at k
  simp only [Function.comp_apply,w.norm_embedding_eq] at k
  exact k.2

private theorem abv_two (v : FinPlace K) :
    v.toPlace.abv 2 = 1 ∨ v.toPlace.abv 2 = 2⁻¹ := by
  have et : ((↑(2:ℕ) : 𝓞 K) : K) = 2 := map_ofNat (algebraMap (𝓞 K) K) 2
  have : v.toPlace.abv 2 ≤ 1 := by simpa only [et] using v.abv_int_le_one (↑(2:ℕ))
  rcases this.eq_or_lt with h|h
  · exact .inl h
  right
  have hm := (v.natCast_mem 2).mp ((v.abv_int_lt_one_iff _).mp (by rwa [et]))
  have he := (Nat.prime_dvd_prime_iff_eq v.p.2 Nat.prime_two).mp hm
  simpa [he] using v.abv_p

theorem Cost.denom [Finite α] (h : Cost S .fin t c) (hc : c ≤ 0) (i : α) :
    Denom (t i) (c+1) := by
  rw [Denom,integral_iff]
  intro v
  have k := (v.toPlace.tariff.charge_le_vec t i).trans (h _ rfl)
  rw [Tariff.charge_le_iff,size,Place.tariff_abs] at k
  rw [map_mul,map_zpow₀]
  split at k
  · rcases abv_two v with e|e
    · rw [e,one_zpow,one_mul]
      exact k.trans (Real.exp_le_one_iff.mpr hc)
    · rw [e,inv_zpow,inv_mul_le_iff₀ (by positivity),mul_one,← Real.rpow_intCast]
      exact (k.trans (exp_le hc)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [Int.lt_floor_add_one (c+1)]))
  · next hv =>
      rw [S.two v hv,one_zpow,one_mul]
      simpa using k

end OAI.NumberTheory.Langlands.Tensor.HeightProof
