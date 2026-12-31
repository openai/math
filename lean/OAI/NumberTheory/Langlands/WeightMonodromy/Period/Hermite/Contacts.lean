module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite.Cyclotomy

/-!
# Weights for contact sums and the Hermite matrix at each end

Count knot exponents in residue classes. We can take the length
to be divisible by even the deepest modulus needed; then the count
is exact. Needed on two parts of a determinant.
-/

@[expose] public section

noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite

open Tilt Finset

variable {p : ℕ} [Fact p.Prime]

def rep (a : ℤ_[p]) (k : ℕ) : ℕ := (a.toZModPow k).val

/-- Membership in a residue class mod p ^ k. -/
abbrev Hit (a : ℤ_[p]) (k j : ℕ) := a.toZModPow k = (j : ZMod (p ^ k))

def wt (a : ℤ_[p]) (k j : ℕ) : ℝ :=
  cp p + ∑ i ∈ range k, if Hit a (i + 1) j then (p : ℝ) ^ (i + 1) else 0

variable {a : ℤ_[p]} {j k h : ℕ}

lemma hit_iff : Hit a k j ↔ (p : ℤ_[p]) ^ k ∣ a - j := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, map_natCast, sub_eq_zero]

lemma hit_mono (ha : Hit a k j) (hh : h ≤ k) : Hit a h j :=
  hit_iff.mpr ((pow_dvd_pow _ hh).trans (hit_iff.mp ha))

lemma rep_spec (a : ℤ_[p]) (k : ℕ) : (p : ℤ_[p]) ^ k ∣ (rep a k : ℤ_[p]) - a := by
  rw [← neg_sub, dvd_neg, ← hit_iff, rep, Hit, ZMod.natCast_zmod_val]

lemma hit_cast {R : Type*} [CommRing R] (hp : (p : R) ^ k = 0)
    (hj : Hit a k j) : (j : R) = rep a k := by
  rw [rep, hj, ZMod.val_natCast]
  simpa [hp] using congrArg (fun n : ℕ => (n : R)) (Nat.mod_add_div j (p ^ k)).symm

lemma wt_succ (a : ℤ_[p]) (k j : ℕ) :
    wt a (k + 1) j = wt a k j + if Hit a (k + 1) j then (p : ℝ) ^ (k + 1) else 0 := by
  rw [wt, wt, sum_range_succ, add_assoc]

lemma wt_hit (ha : Hit a k j) : wt a k j = (p : ℝ) ^ k * cp p := by
  induction k with
  | zero => simp [wt]
  | succ k ih =>
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [wt_succ, ih (hit_mono ha (by omega)), ite_eq_left ha, cp, pow_succ]
    have := sub_pos.mpr hp
    field_simp
    ring

lemma wt_stable (hh : h ≤ k) (hm : ¬ Hit a (h + 1) j) : wt a k j = wt a h j := by
  induction k, hh using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [wt_succ, ih, ite_eq_right (fun hj => hm (hit_mono hj (by omega))), add_zero]

lemma wt_level (a : ℤ_[p]) (k j : ℕ) :
    ∃ r ≤ k, Hit a r j ∧ (Hit a k j ∨ ¬ Hit a (r + 1) j) ∧
      wt a k j = (p : ℝ) ^ r * cp p := by
  by_cases hj : Hit a k j
  · exact ⟨k, le_rfl, hj, .inl hj, wt_hit hj⟩
  obtain ⟨r, hr, hm⟩ := exists_max_image ((range (k + 1)).filter (fun r => Hit a r j)) id
    ⟨0, by simp [hit_iff]⟩
  obtain ⟨hle, hr⟩ := mem_filter.mp hr
  have le := Nat.le_of_lt_succ (mem_range.mp hle)
  have lt : r < k := lt_of_le_of_ne le (by rintro rfl; contradiction)
  have miss : ¬ Hit a (r + 1) j := fun hh =>
    (Nat.lt_succ_self r).not_ge (hm (r + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), hh⟩))
  exact ⟨r, le, hr, .inr miss, (wt_stable le miss).trans (wt_hit hr)⟩

lemma wt_nonneg (a : ℤ_[p]) (k j) : 0 ≤ wt a k j := by
  obtain ⟨_, _, _, _, e⟩ := wt_level a k j
  have := (cp_bounds p).1
  rw [e]
  positivity

lemma wt_le (a : ℤ_[p]) (k j) : wt a k j ≤ (p : ℝ) ^ k * 2 := by
  obtain ⟨_, hr, _, _, e⟩ := wt_level a k j
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [e]
  exact mul_le_mul_of_nonneg (pow_le_pow_right₀ hp hr) (cp_bounds p).2 (by positivity)
    (by positivity)

lemma wt_contact (a : ℤ_[p]) (k j) :
    Deep p (epsPow p a - (eps p).val ^ j) (wt a k j) ∧
      (¬ Hit a k j → Shallow p (epsPow p a - (eps p).val ^ j) (wt a k j)) := by
  obtain ⟨_, _, hit, next', e⟩ := wt_level a k j
  rw [e, ← epsPow_natCast]
  obtain ⟨d, s⟩ := contact _ _ _ (hit_iff.mp hit)
  exact ⟨d, fun h => s (hit_iff.not.mp (next'.resolve_left h))⟩

private lemma hit_sum (a : ℤ_[p]) {N : ℕ} (hd : p ^ k ∣ N) :
    (∑ j ∈ range N, if Hit a k j then (p : ℝ) ^ k else 0) = N := by
  obtain ⟨n, rfl⟩ := hd
  induction n with
  | zero => simp
  | succ n ih =>
    have test (j : ℕ) (hj : j ∈ range (p ^ k)) : Hit a k (p ^ k * n + j) ↔ rep a k = j := by
      rw [Hit, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, rep,
        ← (ZMod.val_injective _).eq_iff, ZMod.val_natCast_of_lt (mem_range.mp hj)]
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_add]
    congr 1
    have hm : rep a k ∈ range (p ^ k) := mem_range.mpr (ZMod.val_lt _)
    rw [sum_eq_single_of_mem _ hm, ite_eq_left ((test _ hm).mpr rfl), Nat.cast_pow]
    exact fun j hj ne => ite_eq_right ((test j hj).not.mpr ne.symm)

lemma wt_sum (a : ℤ_[p]) {N : ℕ} (hd : p ^ k ∣ N) :
    ∑ j ∈ range N, wt a k j = N * (cp p + k) := by
  induction k with
  | zero => simp [wt]
  | succ k ih =>
    simp_rw [wt_succ]
    rw [sum_add_distrib, hit_sum a hd, ih ((pow_dvd_pow _ (Nat.le_succ _)).trans hd),
      Nat.cast_succ, ← add_assoc, mul_add _ _ 1, mul_one]

lemma wt_sum_hit (a : ℤ_[p]) {N : ℕ} (hd : p ^ k ∣ N) (hh : h ≤ k) :
    N * ((k : ℝ) - h) ≤ ∑ j ∈ (range N).filter (Hit a h), wt a k j := by
  calc
    _ = ∑ j ∈ range N, (wt a k j - wt a h j) := by
      rw [sum_sub_distrib, wt_sum a hd, wt_sum a ((pow_dvd_pow _ hh).trans hd)]
      ring
    _ ≤ _ := by
      rw [sum_filter]
      refine sum_le_sum fun j _ => ?_
      split
      · exact sub_le_self _ (wt_nonneg ..)
      · next hmiss =>
          rw [wt_stable hh (fun hx => hmiss (hit_mono hx (by omega))), sub_self]

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite

/-!
## Emission at source
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite

open Tilt Finset Ainf WGauss

variable {p : ℕ} [Fact p.Prime]

private lemma factor_depth {k j m : ℕ} {x y : Ball p} {a : ℤ_[p]} {r : ℝ} (hr : r ≤ 1)
    (hx : Depth p (x ^ (p ^ m)) r)
    (hy : Deep p (y.val ^ (p ^ m) - x.val ^ (p ^ m) * epsPow p a) (p ^ (k + 2))) :
    Deep p (y - x * epsilon p m ^ j) ((r + wt a k j) / p ^ m) ∧
      (¬ Hit a k j → Depth p (y - x * epsilon p m ^ j) ((r + wt a k j) / p ^ m)) := by
  have gap : r + wt a k j < (p : ℝ) ^ (k + 2) := by
    have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hp₁ : 1 ≤ (p : ℝ) ^ k := one_le_pow₀ (by linarith)
    rw [pow_add]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
      (show (2 : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 by gcongr) (by positivity))
    linarith [wt_le a k j]
  change Depth p (x.val ^ (p ^ m)) r at hx
  obtain ⟨deep, shallow⟩ := wt_contact a k j
  have pm := pow_pos (Fact.out : p.Prime).pos m
  rw [← Nat.cast_pow]
  constructor
  · apply deep_root pm
    rw [sub_pow_char_pow, mul_pow, pow_right_comm (_ : Ball p) j, epsilon_pow]
    have h := hx.deep.mul deep
    rw [mul_sub] at h
    exact (hy.mono gap.le).trans h
  · intro miss
    apply depth_root pm
    rw [sub_pow_char_pow, mul_pow, pow_right_comm (_ : Ball p) j, epsilon_pow]
    have h := hx.mul (deep.depth (shallow miss))
    rw [mul_sub] at h
    change Depth p (y.val ^ _ - x.val ^ _ * (eps p).val ^ _) _
    exact h.of_sub (by simpa using hy) gap

private lemma factor_sum {k h m N : ℕ} {x y : Ball p} {a : ℤ_[p]} {r s : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (hr' : r ≤ 1) (hh : h ≤ k) (hd : p ^ k ∣ N)
    (small : (s / p ^ m) * (p ^ k * 2) ≤ 1)
    (hx : Depth p (x ^ (p ^ m)) r)
    (hy : Deep p (y.val ^ (p ^ m) - x.val ^ (p ^ m) * epsPow p a) (p ^ (k + 2))) :
    High s (∏ j ∈ (range N).filter (Hit a h), (teich p y - teich p x * q p m ^ j))
      (s / p ^ m * (N * ((k : ℝ) - h))) ∧
    Low s (∏ j ∈ (range N).filter (¬ Hit a h ·), (teich p y - teich p x * q p m ^ j))
      (s / p ^ m * (N * ((h : ℝ) + 3))) := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  constructor
  · apply High.mono _ (mul_le_mul_of_nonneg_left (wt_sum_hit a hd hh) (by positivity))
    rw [mul_sum]
    refine high_prod hs fun j _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    apply high_red hs
    · rw [map_sub, red_teich, map_mul, red_teich, map_pow, red_q]
      exact (factor_depth hr' hx hy).1.mono (by gcongr; exact le_add_of_nonneg_left hr)
    · rw [← mul_div_assoc, ← div_mul_eq_mul_div]
      exact le_trans (mul_le_mul_of_nonneg_left (wt_le ..) (by positivity)) small
  · have u : ∑ j ∈ (range N).filter (¬ Hit a h ·), (r + wt a h j) ≤ N * ((h : ℝ) + 3) := by
      apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun _ _ _ => add_nonneg hr (wt_nonneg ..)))
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        wt_sum a ((pow_dvd_pow _ hh).trans hd), ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [(cp_bounds p).2]) (by positivity)
    apply Low.mono _ (mul_le_mul_of_nonneg_left u (by positivity))
    rw [mul_sum]
    refine low_prod hs fun j hj => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    apply low_red hs
    rw [map_sub, red_teich, map_mul, red_teich, map_pow, red_q]
    exact ((factor_depth hr' hx (hy.mono (show (p : ℝ) ^ (h + 2) ≤ _ by gcongr))).2
      (mem_filter.mp hj).2).shallow

/-- A joint bound for determinant losses. -/
def latency (d n : ℕ) : ℝ := ((d - 1 : ℕ) : ℝ) * (loss d n + 1)

/-- Numerical conditions for the finite - resolution interpolation bounds
at the source. -/
structure Ready (p d l h k m n : ℕ) (V s : ℝ) : Prop where
  pos : 0 < h
  hk : h ≤ k
  dvd : p ^ k ∣ d * l
  sp : 0 < s
  cap : s ≤ p ^ n
  early : latency d n < h
  outside : s / p ^ m * (((d * l : ℕ) : ℝ) * ((h : ℝ) + 3)) ≤ 1
  inside : s * V + h ≤ s / p ^ m * (((d * l : ℕ) : ℝ) * ((k : ℝ) - h))

variable {d l h k m n : ℕ} [NeZero d] {V s : ℝ}

abbrev Pattern (p : ℕ) [Fact p.Prime] (d l m : ℕ) := Form d l (q p m) (Z p)

theorem emission (F : Pattern p d l m) (hready : Ready p d l h k m n V s)
    (hl : 0 < l)
    {x y : Ball p} {a : ℤ_[p]} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : Depth p (x ^ (p ^ m)) r)
    (hy : Deep p (y.val ^ (p ^ m) - x.val ^ (p ^ m) * epsPow p a) (p ^ (k + 2))) :
    ∃ T : Mat d (AinfC p),
      Low s T.det (latency d n) ∧ ∀ i j,
        ∃ z : Ball p, Deep p z V ∧ ∃ b c,
          F.ray (teich p x) (teich p y) i j - (rep a h : AinfC p) ^ i.val * T 0 j =
            teich p z * b + p ^ h * c := by
  obtain ⟨hpos, hk, dvd, hs, cap, early, outside, inside⟩ := hready
  have small : s / p ^ m * (p ^ k * 2) ≤ 1 := by
    apply le_trans _ outside
    gcongr
    · exact_mod_cast Nat.le_of_dvd (mul_pos (NeZero.pos _) hl) dvd
    · linarith [(Nat.cast_nonneg (α := ℝ)) h]
  obtain ⟨hi, lo⟩ := factor_sum hs hr hr' hk dvd small hx hy
  have nx : x ≠ 0 := (depth_root (pow_pos (Fact.out : p.Prime).pos _) hx).ne_zero
  have nx' : teich p x ≠ 0 := fun e => nx ((red_teich _).symm.trans (by rw [e, map_zero]))
  obtain ⟨T, hd, hT⟩ := F.source (cut p h) Ideal.Quotient.mk_surjective
    (teich p x) (teich p y) nx' (by
      intro i j ne
      rw [← map_sub]
      refine cut_regular ?_ _
      rw [← mul_sub, map_mul, red_teich, map_sub, map_pow, map_pow, red_q]
      exact mul_ne_zero nx (sub_ne_zero.mpr ((epsilon_inj p m).ne ne)))
    (rep a h) (Hit a h) (fun j hj => hit_cast (by
      rw [← map_natCast (cut p h), ← map_pow, cut_zero]) hj)
  exact ⟨T, cut_low hs (low_pow hs ((low_cost _ _ _ hs cap).mul (lo.mono outside) hs) _) early hd,
    fun i j => cut_nil hpos hs hi inside (hT i j)⟩

theorem focus (F : Pattern p d l m) (hs : 0 < s) (hn : s ≤ p ^ n)
    {x y : Ball p} {r t : ℝ} (hx : Depth p x r) (hy : Depth p y t)
    (hlt : t < r) :
    ∃ (z : Ball p) (T : Mat d (AinfC p)), Depth p z (((d - 1 : ℕ) : ℝ) * l * t) ∧
      Low s T.det (latency d n) ∧
      F.ray (teich p x) (teich p y) = teich p z • T := by
  obtain ⟨a, rfl⟩ := dvd_ball ((hx.deep.norm_lt_norm hy.shallow hlt).le)
  have ha := hx.cancel_left hy
  have ne : teich p a ≠ 0 :=
    fun e => ha.ne_zero ((red_teich _).symm.trans (by rw [e, map_zero]))
  refine ⟨y ^ ((d - 1) * l), F.ray (teich p a) 1, ?_, ?_, ?_⟩
  · rw [← Nat.cast_mul]
    exact hy.pow _
  · rw [F.ray_det _ _ ne]
    refine low_pow hs ((low_cost _ _ _ hs hn).mul ?_ hs) _
    have : ∑ _ ∈ range (d * l), s * 0 ≤ 1 := by simp
    apply Low.mono _ this
    refine low_prod hs (fun j _ => low_red hs ?_)
    rw [map_sub, map_one, map_mul, red_teich]
    exact shallow_one.sub (ha.deep.mul_of_zero (deep_zero_iff.mpr (red _).property))
      (sub_pos.mpr hlt)
  · rw [map_mul, map_pow, ← F.ray_scale, mul_one]

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite
