module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale
public import OAI.NumberTheory.Langlands.Lifts
public import OAI.NumberTheory.Langlands.PrimeDefs

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Scale envelopes and the low side for sparse incidence

Take `T` at least a threshold, including all fixed and coarse-field parameters.
Widths `T^1024 ≤ H ≤ exp T`, common tap parameter `T ≤ M ≤ exp T`.
All low sides use the single cell [0,1 / 16), and labels lifting a single coarse
label. All high sides are on intervals [lo,hi) deeply negative (`Fits`).

The incidence engine then applies with `R=T`, `τ=T^-512`; its relative
fee is at most `T^-256`. Thus (after other errors) we can conservatively aim
for total relative errors `T^-1`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse

open Incidence Real

/-- The engine scale. -/
@[expose] def scale (T H : ℝ) : Scale where
  R := T
  τ := (T ^ 512)⁻¹
  H := H
  d := 1

@[simp] lemma scale_vol (T H : ℝ) : (scale T H).vol = H := mul_one _

/-- Dimensions besides `T`. -/
structure Size (T H M : ℝ) : Prop where
  H_min : T ^ 1024 ≤ H
  H_max : H ≤ exp T
  M_min : T ≤ M
  M_max : M ≤ exp T

/-- The low mesh. -/
@[expose] def basin {K₀ K : GField} (h : K₀ ≤ K) (g : K₀.G) : Meshed K.G Unit where
  I := ⟨0, 1 / 16⟩
  S := GField.lifts h {g}
  cell _ := ⟨0, 1 / 16⟩

/-- Low order depends only on coarse field. -/
@[expose] def lowOrder (K₀ : GField) : ℝ :=
  K₀.d / (exp (1 / 16) - 1)

/-- High mesh fit conditions. -/
structure Fits (T H M : ℝ) {G ι : Type*} (Q : Meshed G ι) : Prop where
  lo : -T ≤ Q.I.lo
  hi : Q.I.hi ≤ 0
  ord_min : 1 ≤ Q.highOrd H
  ord_max : Q.highOrd H ≤ M
  deep : T ^ 1024 * Q.highOrd H ^ 3 ≤ exp (-Q.I.hi)
  fine : Q.Fine (1 / 16)
  count : (Nat.card ι : ℝ) ≤ exp T

variable {K₀ K : GField} (h : K₀ ≤ K) (g : K₀.G)

lemma good_basin : (basin h g).Good := by
  have hp : (basin h g).I.Pos := by
    show (0 : ℝ) < 1 / 16
    norm_num
  exact ⟨⟨hp, by simp [basin]⟩, fun _ => hp, fun _ => le_rfl,
    fun hs => ⟨(), hs⟩, fun _ => rfl⟩

lemma fine_basin : (basin h g).Fine (1 / 16) := by
  intro i
  exact le_of_eq (sub_zero _)

lemma density_basin : (basin h g).density = 1 / K₀.d := by
  rw [Side.density, K.card_G, div_eq_div_iff
    (Nat.cast_ne_zero.mpr K.d_pos.ne') (Nat.cast_ne_zero.mpr K₀.d_pos.ne')]
  simp [basin, ← Nat.cast_mul, GField.card_lifts]

lemma lowOrd_basin : (basin h g).lowOrd 1 = lowOrder K₀ := by
  rw [Side.lowOrd, Side.vert, density_basin, lowOrder]
  simp [basin, Seg.cost, div_eq_mul_inv, mul_comm]

lemma lowMass_basin (H : ℝ) (z : (basin h g).Vert) :
    (basin h g).lowMass H z = H / (basin h g).S.card := by
  have hn : (basin h g).I.cost ≠ 0 :=
    sub_ne_zero.mpr (exp_lt_exp.mpr (good_basin h g).pos).ne'
  change H * ((basin h g).I.cost / _) / _ = _
  rw [div_self hn, mul_one]

lemma exp_sixteenth : exp (1 / 16) ≤ 2 := by
  rw [← inv_inv (exp _), ← exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  exact (le_trans (by norm_num) (add_one_le_exp _))

lemma one_le_lowOrder (K₀ : GField) : 1 ≤ lowOrder K₀ := by
  rw [lowOrder, one_le_div (sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num)))]
  exact le_trans (by linarith only [exp_sixteenth]) (show (1 : ℝ) ≤ K₀.d by exact_mod_cast K₀.d_pos)

variable {T H M : ℝ}

lemma Size.one_le_H (hs : Size T H M) (ht : 1 ≤ T) : 1 ≤ H :=
  (one_le_pow₀ ht).trans hs.H_min

lemma quality_basin (ht : 0 ≤ T) : (basin h g).Quality T (1 / 16) where
  partition := (good_basin h g).partition
  fine := fine_basin h g
  count := by
    simpa using (one_le_exp (by positivity : 0 ≤ 100 * T))

lemma Size.valid (hs : Size T H M) (ht0 : 2 ^ 100 ≤ T) :
    (scale T H).Valid := by
  have ht : 1 ≤ T := le_trans (one_le_pow₀ (by norm_num)) ht0
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have hn : exp (-T) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht'.le)
  refine ⟨ht0, ?_, ?_, hn.trans (hs.one_le_H ht), hs.H_max, hn, one_le_exp ht'.le⟩
  · change exp (-T) ≤ (T ^ 512)⁻¹
    rw [exp_neg, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos ht' _) <|
      ((pow_le_pow_right₀ ht (by decide : 512 ≤ 1024)).trans hs.H_min).trans hs.H_max
  · change (T ^ 512)⁻¹ * T ^ 5 ≤ 1
    rw [inv_mul_le_iff₀ (pow_pos ht' _), mul_one]
    exact pow_le_pow_right₀ ht (by decide)

lemma scale_ε (ht : 1 ≤ T) : (scale T H).ε ≤ (T ^ 256)⁻¹ := by
  have ht' : 0 < T := zero_lt_one.trans_le ht
  change T ^ 200 * (T ^ 512)⁻¹ ≤ _
  rw [← mul_one ((T ^ 256)⁻¹), le_inv_mul_iff₀ (pow_pos ht' _)]
  rw [← mul_assoc, ← pow_add, mul_inv_le_iff₀ (pow_pos ht' _), one_mul]
  exact pow_le_pow_right₀ ht (by decide)

lemma Size.low (hs : Size T H M) (ht2 : 2 ≤ T) (hl : lowOrder K₀ ≤ T) :
    (scale T H).Low (basin h g).toSide := by
  have ht : 1 ≤ T := le_trans (by norm_num) ht2
  have ht' : 0 < T := zero_lt_one.trans_le ht
  refine ⟨(good_basin h g).toGood, neg_nonpos.mpr ht'.le,
    le_trans (by show (1 : ℝ) / 16 ≤ 2; norm_num) ht2, ?_, ?_⟩
  · change exp (1 / 16 - 0) ≤ T
    rw [sub_zero]
    exact exp_sixteenth.trans ht2
  · rw [scale_vol]
    change (basin h g).lowOrd 1 ^ 2 * exp (1 / 16) ≤ (T ^ 512)⁻¹ * H
    rw [lowOrd_basin, le_inv_mul_iff₀ (pow_pos ht' _)]
    calc
      _ ≤ T ^ 512 * (T ^ 2 * T) := by
        have : 0 ≤ lowOrder K₀ := zero_le_one.trans (one_le_lowOrder _)
        have := exp_sixteenth.trans ht2
        gcongr
      _ ≤ T ^ 1024 := by
        rw [← pow_succ, ← pow_add]
        exact pow_le_pow_right₀ ht (by decide)
      _ ≤ _ := hs.H_min

variable {ι : Type*} {G : Type*} {Q : Meshed G ι}

lemma Fits.quality (hf : Fits T H M Q) (ht : 0 ≤ T) (hq : Q.Good) :
    Q.Quality T (1 / 16) where
  partition := hq.partition
  fine := hf.fine
  count := hf.count.trans (exp_le_exp.mpr (by linarith only [ht]))

lemma Fits.deep' (hf : Fits T H M Q) (ht : 0 < T) {n : ℕ} (hn : n ≤ 3) :
    Q.highOrd H ^ n * exp Q.I.hi ≤ (T ^ 1024)⁻¹ := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hf.ord_min hn)
    (exp_pos _).le).trans ?_
  rw [← mul_one ((T ^ 1024)⁻¹), le_inv_mul_iff₀ (pow_pos ht _), ← mul_assoc,
    ← le_div_iff₀ (exp_pos _), one_div, ← exp_neg]
  exact hf.deep

lemma Fits.high (hf : Fits T H M Q) (hs : Size T H M) (ht : 1 ≤ T) (hq : Q.Good) :
    (scale T H).High Q.toSide := by
  have ht' : 0 < T := zero_lt_one.trans_le ht
  refine ⟨hq.toGood, hf.lo, hf.hi.trans ht'.le, ?_⟩
  rw [scale_vol]
  refine (hf.deep' ht' (by decide : 2 ≤ 3)).trans ?_
  calc
    _ ≤ (T ^ 512)⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (pow_pos ht' _) (pow_le_pow_right₀ ht (by decide))
    _ ≤ (T ^ 512)⁻¹ * H := le_mul_of_one_le_right (by positivity) (hs.one_le_H ht)

lemma Fits.strong {Q : Meshed K.G ι} (hf : Fits T H M Q) (hs : Size T H M) (ht : 1 ≤ T) :
    (scale T H).Strong (basin h g).toSide Q.toSide := by
  have ht' : 0 < T := zero_lt_one.trans_le ht
  rw [Scale.Strong, scale_vol]
  refine (hf.deep' ht' le_rfl).trans ?_
  change _ ≤ ((T ^ 512)⁻¹) ^ 2 * H * (basin h g).lowOrd 1
  rw [inv_pow, ← pow_mul, lowOrd_basin, mul_assoc]
  exact le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (hs.one_le_H ht) (one_le_lowOrder K₀))


/-- Observation taps at primes, shared for all basin sides (even across scales). -/
@[expose] def tap (M : ℝ) (p : Nat.Primes) : ℝ :=
  if logPrime p ≤ 2 * M then 4 * M ^ 2 * (p.val : ℝ)⁻¹ else 0

lemma tap_nonneg (M : ℝ) (p : Nat.Primes) : 0 ≤ tap M p := by
  rw [tap]
  split <;> positivity

lemma Fits.tap {p : Nat.Primes} (hf : Fits T H M Q)
    (hp : logPrime p ≤ 2 * M) :
    Q.highOrd H * exp (basin h g).I.hi * (logPrime p * exp (-logPrime p)) ≤ tap M p := by
  have hu : 0 ≤ Q.highOrd H := zero_le_one.trans hf.ord_min
  have hp' : 0 ≤ logPrime p :=
    log_nonneg (by exact_mod_cast p.property.one_lt.le)
  rw [Sparse.tap, ite_eq_left hp, ← mul_assoc, exp_neg, logPrime,
    exp_log (by exact_mod_cast p.property.pos)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change Q.highOrd H * exp (1 / 16) * logPrime p ≤ _
  rw [show 4 * M ^ 2 = M * 2 * (2 * M) by ring]
  have := exp_sixteenth
  have := hf.ord_max
  have := hu.trans hf.ord_max
  gcongr

lemma tap_sum (hm : 0 ≤ M) (s : Finset Nat.Primes) :
    ∑ p ∈ s, tap M p ≤ 4 * M ^ 2 * (1 + 2 * M) := by
  let v : Nat.Primes ↪ ℕ := ⟨fun p => p.val, fun _ _ => Subtype.ext⟩
  let s' := s.filter fun p => logPrime p ≤ 2 * M
  have hs : s'.map v ⊆ Finset.Icc 1 ⌊exp (2 * M)⌋₊ := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    have hl := (Finset.mem_filter.mp hp).2
    exact Finset.mem_Icc.mpr ⟨p.property.one_lt.le, Nat.le_floor
      ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp hl)⟩
  have hw := harmonic_floor_le_one_add_log (exp (2 * M)) (one_le_exp (by positivity))
  rw [harmonic_eq_sum_Icc, log_exp] at hw
  push_cast at hw
  unfold tap
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.sum_map s' v (fun n => (n : ℝ)⁻¹)).symm.le.trans <|
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans hw

lemma Size.tap_budget (hs : Size T H M) (ht : 16 ≤ T) (s : Finset Nat.Primes) :
    (∑ p ∈ s, tap M p) + 1 ≤ exp (100 * T) := by
  have hm := ht.trans hs.M_min
  have hm1 : 1 ≤ M := le_trans (by norm_num) hm
  have hm0 := zero_le_one.trans hm1
  calc
    _ ≤ 4 * M ^ 2 * (1 + 2 * M) + 1 := by gcongr; exact tap_sum hm0 s
    _ ≤ 4 * M ^ 2 * (M + 2 * M) + 4 * M ^ 3 := by
      have hp : 1 ≤ 4 * M ^ 3 :=
        one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hm1)
      gcongr
    _ = 16 * M ^ 3 := by ring
    _ ≤ M * M ^ 3 := by gcongr
    _ ≤ M ^ 100 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hm1 (by decide)
    _ ≤ exp T ^ 100 := by gcongr; exact hs.M_max
    _ = _ := by rw [← exp_nat_mul]; norm_num

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse
