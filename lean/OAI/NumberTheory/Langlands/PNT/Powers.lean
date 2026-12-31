module

public import OAI.NumberTheory.Langlands.PNT.Higher
public import OAI.NumberTheory.Langlands.PNT.PrimeTrivial
import OAI.NumberTheory.Langlands.FinPlace.OverPrime
import Mathlib.NumberTheory.Chebyshev

/-!
# Chebyshev bounds including higher powers
-/

public section

namespace OAI.NumberTheory.Langlands.PNT

open Real Finset

variable {K : Type} [Field K] [NumberField K]

private theorem prime_total {T : ℝ} :
    ∑ p ∈ primes.through (exp T), primes.L p ≤ 3 * exp T := by
  have : ∑ p ∈ primes.through (exp T), primes.L p = Chebyshev.theta (exp T) := by
    unfold Chebyshev.theta
    refine sum_bij (fun p _ => p.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    · intro p hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨p.property.pos, Nat.le_floor (primes.mem_through.mp hp)⟩,
        p.property⟩
    · intro n hn
      obtain ⟨hl,hp⟩ := mem_filter.mp hn
      exact ⟨⟨n,hp⟩, primes.mem_through.mpr <|
        (Nat.le_floor_iff (exp_pos T).le).mp (mem_Ioc.mp hl).2, rfl⟩
  rw [this]
  refine (Chebyshev.theta_le_log4_mul_x (exp_pos _).le).trans ?_
  gcongr
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

theorem card_primes_time {T : ℝ} (hT : 0 ≤ T) :
    (primes.through (exp T)).card * T ≤ 8 * exp T := by
  let s := primes.through (exp T)
  let t := primes.through (exp (T/2))
  have ts : t ⊆ s := primes.through_mono (exp_le_exp.mpr (by linarith))
  have hi : ∑ _p ∈ s \ t, T ≤ 6 * exp T := calc
    _ ≤ ∑ p ∈ s \ t, 2 * primes.L p := sum_le_sum fun p hp => by
      have := (mem_sdiff.mp hp).2
      rw [show t = _ from rfl, primes.mem_through, ← primes.exp_L, exp_le_exp] at this
      linarith
    _ ≤ ∑ p ∈ s, 2 * primes.L p := sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun p _ _ => mul_nonneg (by norm_num) (primes.L_pos p).le)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left prime_total (by norm_num)).trans_eq (by ring)
  have hi' : ∑ _p ∈ t, T ≤ 2 * exp T := calc
    _ = t.card * T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ exp (T/2) * (2 * exp (T/2)) :=
      mul_le_mul (card_primes_through (exp_pos _).le) (by linarith [add_one_le_exp (T/2)]) hT
        (exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← exp_add, add_halves]
  change s.card * T ≤ _
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sdiff ts]
  exact (add_le_add hi hi').trans_eq (by ring)

variable {T : ℝ}

theorem card_places_time (hT : 0 ≤ T)
    {s : Finset (FinPlace K)} (h : ∀ v ∈ s, (ideals K).L v ≤ T) :
    s.card * T ≤ Module.finrank ℚ K * (8 * exp T) := by
  have h' : ∀ v ∈ s, v.p ∈ primes.through (exp T) := by
    intro v hv; rw [primes.mem_through]
    refine (Nat.cast_le.mpr v.p_le_q).trans ?_
    exact ((ideals K).exp_L v).ge.trans (exp_le_exp.mpr (h v hv))
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_places_of_p_mem h')) hT).trans
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (card_primes_time hT) (by positivity)

/-- Chebyshev estimate over prime powers with exponent at least `r`. -/
theorem power_sum_time (hT : 0 ≤ T) {r : ℕ} (hr : 0 < r) {ι : Type*}
    (v : ι → FinPlace K) (k : ι → ℕ) {s : Finset ι}
    (hi : Set.InjOn (fun i => (v i, k i)) s)
    (hk : ∀ i ∈ s, r ≤ k i)
    (ht : ∀ i ∈ s, k i * (ideals K).L (v i) ≤ T) :
    ∑ i ∈ s, (ideals K).L (v i) ≤ Module.finrank ℚ K * (8 * r * exp (T / r)) := by
  classical
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  let L := (ideals K).L
  have fibre (w : FinPlace K) :
      ∑ i ∈ s with v i = w, L (v i) ≤ T := by
    let f := s.filter (v · = w)
    rcases f.eq_empty_or_nonempty with e|ne
    · change ∑ i ∈ f, _ ≤ T; rwa [e, sum_empty]
    obtain ⟨i,hf,hm⟩ := f.exists_max_image k ne
    have hc : f.card ≤ (Ioc 0 (k i)).card := by
      refine card_le_card_of_injOn k (fun j hj =>
        mem_Ioc.mpr ⟨hr.trans_le (hk j (mem_filter.mp hj).1), hm j hj⟩) ?_
      intro a ha b hb e
      obtain ⟨ha,h₁⟩ := mem_filter.mp ha
      obtain ⟨hb,h₂⟩ := mem_filter.mp hb
      exact hi ha hb (Prod.ext (h₁.trans h₂.symm) e)
    rw [Nat.card_Ioc, tsub_zero] at hc
    calc
      _ = ∑ _j ∈ f, L (v i) := sum_congr rfl fun j hj => congrArg L
        ((mem_filter.mp hj).2.trans (mem_filter.mp hf).2.symm)
      _ ≤ k i * L (v i) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ((ideals K).L_pos _).le
      _ ≤ T := ht i (mem_filter.mp hf).1
  have ht' : ∀ w ∈ s.image v, L w ≤ T / r := by
    intro w hw
    obtain ⟨i,hf,rfl⟩ := mem_image.mp hw
    rw [le_div_iff₀ rp, mul_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk i hf)) ((ideals K).L_pos _).le).trans
      (ht i hf)
  calc
    _ = ∑ w ∈ s.image v, ∑ i ∈ s with v i = w, L (v i) :=
      (sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem v h) _).symm
    _ ≤ ∑ _w ∈ s.image v, T := sum_le_sum (fun w _ => fibre w)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_right (card_places_time (div_nonneg hT rp.le) ht') rp.le
      rw [mul_assoc, div_mul_cancel₀ _ rp.ne'] at this
      exact this.trans_eq (by ring)

end OAI.NumberTheory.Langlands.PNT
