module

public import OAI.NumberTheory.RankCircuits.Place.Frame
public import OAI.NumberTheory.RankCircuits.Place.Wild
public import OAI.NumberTheory.RankCircuits.Place.Uniformizer
public import OAI.NumberTheory.RankCircuits.Place.Split

/-! # Adelic approximation, completing Place API -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter Real

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace AdFrame

open Matrix Classical

private lemma round_avoid {ι : Type*} [Nonempty ι] {X : Type*} {f : (ι → ℤ) → X}
    (h : Function.Injective f) (x : X) (y : ι → ℝ) :
    ∃ v, f v ≠ x ∧ ∀ i, |(v i : ℝ) - y i| ≤ 1 := by
  let v i := ⌊y i⌋
  by_cases hv : f v = x
  · refine ⟨v + 1, fun he => ?_, fun i => ?_⟩
    · simpa using h (he.trans hv.symm)
    · simp [v,abs_le]
      constructor <;> linarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]
  · exact ⟨v,hv,fun i => by
      simp [v,abs_le]
      constructor <;> linarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]⟩

lemma round_arch (a : Divisor K) (ha : adelicCost K ≤ a.deg) (x : K) (y : Arch K → ℝ) :
    ∃ t : lat a, (t : K) ≠ x ∧ ∀ i, |coord a i t - y i| ≤ 1 := by
  obtain ⟨b,hb,_⟩ := reduced a
  let z := (gl b)⁻¹.val *ᵥ y
  have hz : mat b *ᵥ z = y := by
    change (gl b).val *ᵥ (_ *ᵥ _) = _
    simp [mulVec_mulVec]
  obtain ⟨v,hne,hv⟩ := round_avoid (Subtype.val_injective.comp b.equivFun.symm.injective) x z
  refine ⟨b.equivFun.symm v,hne,fun i => ?_⟩
  have e := mulVec_sub (mat b) (Frames.zv v) z
  rw [hz,mat_vec] at e
  change |((fun i => coord a i (b.equivFun.symm v)) - y) i| ≤ 1
  rw [← e]
  simp only [mulVec,dotProduct,Pi.sub_apply]
  calc
    _ ≤ ∑ _ : Arch K, exp (flatCost K - a.deg) :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hv j)).trans (hb i j))
    _ ≤ 1 := by
      rw [Finset.sum_const, Finset.card_univ, card_arch, nsmul_eq_mul,
        ← exp_log (deg_cast_pos K), ← exp_add, exp_le_one_iff]
      unfold flatCost
      unfold adelicCost at ha
      nlinarith [Divisor.log_nat_nonneg (finrank ℚ K)]

lemma approx (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w) :
    ∃ x ≠ 0, ∀ v : Place K, v.abs (x - b v) ≤ exp (a v) := by
  obtain ⟨x,hx⟩ := weak_fin (fun v => b (.fin v)) (fun _ _ => hb')
    (fun v => exp (a (.fin v))) (fun _ => exp_pos _) (by
      simpa using (cofinite_place _).mp (hb.and a.cofinite))
  obtain ⟨t,hne,ht⟩ := round_arch a ha (-x) (fun σ => coord a σ (b (.arch σ) - x))
  have he (σ) : |coord a σ (t + x - b (.arch σ))| ≤ 1 := by
    rw [show t + x - b (.arch σ) = (t : K) - (b (.arch σ) - x) by abel, map_sub]
    exact ht σ
  refine ⟨t + x,mt eq_neg_of_add_eq_zero_left hne,?_⟩
  rintro (σ | v)
  · have h' := he (star σ)
    rw [hb' (arch_abs_star _)] at h'
    have h := norm_scaled _ _ _ _ (he σ) h'
    rwa [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one] at h
  · rw [add_sub_assoc]
    exact (v.ultra ..).trans (max_le (t.prop v) (hx v))

end AdFrame

theorem placeAPI : PlaceAPI where
  approx := AdFrame.approx
  unram_iff := unram_iff_inertia
  unram_norm := Unram.le_inv_p
  frobeniusAt_spec := pad_frob_spec
  eq_frobeniusAt := pad_frob_unique
  frobeniusAt_norm v x := DFunLike.congr_fun (pad_frob_spec v).av x
  diffLog_le _ _ _ _ _ := PadTrace.diff_bound
  rdLog_le _ _ _ _ := PadTrace.rd_bound
  exists_split := pad_exists_split

end OAI.NumberTheory.RankCircuits
