module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chip.Length
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Ainf.Gauss
import OAI.NumberTheory.Langlands.Ainf.GaussBasic
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Counting a coefficient box

Taking the common cyclic scale of all depths in a finite
Ainf expansion.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chip

open ArithmeticGeometry.Langlands Langlands

variable {p : ℕ} [Fact p.Prime]

public theorem rational_qpbar {x : QpBar p} (hx : x ≠ 0) :
    ∃ q : ℚ, Depth p x q := by
  have hxi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral _
  refine ⟨((minpoly ℚ_[p] x).coeff 0).valuation / ((minpoly ℚ_[p] x).natDegree : ℚ), ?_⟩
  rw [Depth, pRad, NormedAlgebra.norm_eq_spectralNorm ℚ_[p],
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero hxi hx),
    ← Real.rpow_intCast, ← Real.rpow_mul (by positivity), Int.cast_neg,
    neg_mul, mul_one_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

public theorem rational_cp {x : Cp p} (hx : x ≠ 0) : ∃ q : ℚ, Depth p x q := by
  obtain ⟨y, hy⟩ := (Cp.denseRange p).exists_dist_lt x (norm_pos_iff.mpr hx)
  rw [dist_comm, dist_eq_norm_sub] at hy
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hy.ne
  rw [sub_add_cancel, max_eq_right hy.le, norm_algebraMap'] at h
  obtain ⟨q, hq⟩ := rational_qpbar (show y ≠ 0 by rwa [← norm_ne_zero_iff, h, norm_ne_zero_iff])
  exact ⟨q, hq.of_norm_eq h.symm⟩

local notation "O" => unitBall (Tilt p (Cp p))

private theorem grid {s : Finset ℕ} {f : ℕ → O} (hf : ∀ i ∈ s, f i ≠ 0)
    {M : ℝ} (hm : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ M ∧ (∃ x : O, Depth p x δ) ∧
      ∀ i ∈ s, ∃ n : ℕ, Depth p (f i) (n * δ) := by
  have h (i : ℕ) : ∃ q : ℚ, i ∈ s → Depth p (f i) q := by
    by_cases hi : i ∈ s
    · have hz : (f i).val.sharp ≠ 0 := by
        rw [← norm_ne_zero_iff, Tilt.norm_sharp]
        exact norm_ne_zero_iff.mpr (fun h => hf i hi (Subtype.ext h))
      obtain ⟨q, hq⟩ := rational_cp hz
      exact ⟨q, fun _ => hq.of_norm_eq (Tilt.norm_sharp _).symm⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose q hq using h
  obtain ⟨k, hk⟩ := exists_nat_gt (1/M)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_trans (by positivity) hk)
  let N := k * ∏ i ∈ s, (q i).den
  have hkN : k ≤ N := Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => (q i).den_pos)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (hk0.trans_le hkN)
  refine ⟨1/N, by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hN, mul_comm, ← div_le_iff₀ hm]
    exact hk.le.trans (Nat.cast_le.mpr hkN)
  · have hd := Tilt.depth_scale p (1 / N)
    push_cast at hd
    exact ⟨⟨_, (mem_unitBall _).mpr (deep_zero_iff.mp (hd.deep.mono (by positivity)))⟩, hd⟩
  intro i hi
  obtain ⟨b, hb⟩ : (q i).den ∣ N := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  have hqi : 0 ≤ (q i : ℝ) :=
    (hq i hi).deep_iff.mp (deep_zero_iff.mpr ((mem_unitBall _).mp (f i).2))
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr (show 0 ≤ q i by exact_mod_cast hqi))
  refine ⟨a*b, (hq i hi).depth_iff.mpr ?_⟩
  rw [mul_one_div, eq_div_iff hN.ne', hb, Nat.cast_mul, ← mul_assoc]
  have he := congrArg (fun x : ℚ => (x : ℝ)) (Rat.num_div_den (q i)).symm
  rw [ha] at he
  push_cast at he
  rw [(eq_div_iff (Nat.cast_ne_zero.mpr (q i).den_pos.ne')).mp he, Nat.cast_mul]

private theorem divides {x y : O} {d : ℝ} (hx : Depth p x d) (hy : Depth p y d) :
    x ∣ y := by
  change Depth p x.val d at hx
  change Depth p y.val d at hy
  have h := hy.div hx
  rw [sub_self] at h
  exact ⟨⟨_, (mem_unitBall _).mpr (deep_zero_iff.mp h.deep)⟩,
    Subtype.ext (mul_div_cancel₀ _ hx.ne_zero).symm⟩

local notation "τ" => WittVector.teichmuller p

private theorem factor {x y : O} {d : ℝ} (hx : Depth p x d) (hy : Depth p y d) :
    ∃ c : AinfC p, IsUnit c ∧ τ y = τ x * c := by
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd (divides hx hy) (divides hy hx)
  exact ⟨τ u, u.isUnit.map _, by rw [← map_mul, hu]⟩

open scoped Langlands.Ac

variable {C : Ac} [Abel C] {X : C}

public theorem coefficient_loss
    (φ : AinfC p →+* Mor X X) (ℓ : Length C ℝ) (U : Sb X)
    {n : ℕ} (hn : 0 < n)
    {M D : ℝ} (hm : 0 < M) (hd : ℓ.sb U ≤ D)
    (hu : ∀ z, (φ z).push U ≤ U)
    (hp : φ (p ^ n) = 0)
    (hk : ∀ x : O, Deep p x M → (φ (τ x)).push U = ⊥)
    (hh : ∀ (x : O) (δ : ℝ), Depth p x δ →
      ℓ.sb U - ℓ.sb ((φ p).push U ⊔ (φ (τ x)).push U) ≤ δ / M * (D / n))
    {z : AinfC p} {a : ℝ} (hz : Ainf.Low (n / M) z a) :
    ℓ.sb U - ℓ.sb ((φ z).push U) ≤ 2 * a / n * D := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hD : 0 ≤ D := (ℓ.sb_nonneg _).trans hd
  have hnm : 0 < n / M := div_pos hn' hm
  obtain ⟨i, hi⟩ := (Ainf.low_iff_digit hnm).mp hz
  change Shallow p (z.digit i) _ at hi
  by_cases ha : (n : ℝ) ≤ a
  · exact (sub_le_self _ (ℓ.sb_nonneg _)).trans (hd.trans
      (le_mul_of_one_le_left hD ((one_le_div hn').mpr (by linarith))))
  let s := (Finset.range n).filter fun k => z.digit k ≠ 0
  have his : i ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hi.ne_zero⟩
    have he : Deep p (z.digit i) 0 :=
      deep_zero_iff.mpr ((mem_unitBall _).mp (z.digit i).2)
    have hi0 := (le_div_iff₀ hnm).mp (he.le hi)
    rw [zero_mul, sub_nonneg] at hi0
    exact_mod_cast (hi0.trans_lt (lt_of_not_ge ha))
  obtain ⟨δ, hδ, hδm, ⟨x, hx⟩, hg⟩ :=
    grid (s := s) (f := z.digit) (fun k hk => (Finset.mem_filter.mp hk).2) hm
  choose! j hj using hg
  choose! c hc heq using fun k hk => factor (hx.pow (j k)) (hj k hk)
  have he : φ (∑ k ∈ s, (p : AinfC p)^k * τ x ^ j k * c k) = φ z := by
    have hs : (∑ k ∈ s, (p : AinfC p)^k * τ x ^ j k * c k) =
        ∑ k ∈ Finset.range n, τ (z.digit k) * p ^ k := by
      refine (Finset.sum_congr rfl (g := fun k => τ (z.digit k) * p ^ k) ?_).trans ?_
      · intro k hk
        rw [heq k hk, map_pow, mul_assoc, mul_comm]
      · exact Finset.sum_filter_of_ne (fun k _ h h0 => h (by rw [h0]; simp))
    rw [hs, eq_comm, ← sub_eq_zero, ← map_sub]
    obtain ⟨y, hy⟩ := z.dvd_sub_sum n
    rw [hy, map_mul, hp, zero_mul]
  let b := ⌈M / δ⌉₊
  have hb : (φ (τ x ^ b)).push U = ⊥ := by
    rw [← map_pow]
    exact hk _ ((hx.pow _).deep.mono ((div_le_iff₀ hδ).mp (Nat.le_ceil _)))
  refine (box_loss φ U hu ℓ (φ z) (d := fun k => (k, j k))
    (x := p) (a := n) (by rw [hp, Mor.zero_push]) hb
    ((congrArg (fun f : Mor X X => f.push U) he).le)
    (fun _ _ e => congrArg Prod.fst e) hc his).trans ?_
  change (i * (b : ℝ) + n * (j i : ℝ)) * _ ≤ _
  refine (mul_le_mul_of_nonneg_left (hh x δ hx) (by positivity)).trans ?_
  have hi' := (hj i his).shallow_iff.mp hi
  rw [le_div_iff₀ hnm] at hi'
  have hb' : (b : ℝ) * δ ≤ 2 * M := by
    have : (b : ℝ) - 1 ≤ M / δ :=
      sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le
    rw [le_div_iff₀ hδ] at this
    linarith only [this, hδm]
  have h1 : (b : ℝ) * δ / M ≤ 2 := (div_le_iff₀ hm).mpr hb'
  have h2 : (i * (b : ℝ) + n * (j i : ℝ)) * (δ / M) ≤ 2 * a := by
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) i)
    have : 0 ≤ (j i : ℝ) * δ * (n / M) := by positivity
    linear_combination h3 + 2 * hi' + this
  rw [← mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

end OAI.NumberTheory.Langlands.WeightMonodromy.Chip
