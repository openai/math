module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.KTScore
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympTools

/-!
# Arithmetic samples with a level of distribution

Consider a positive integer sampled from a finite population (allowing
multiplicities). We assume:

* polynomial size;
* divisibility by small numbers has about the right frequency.

Main results:

* `Level.mean_delta`: mean Δ bound, allowing a subpower of log.
  This is for use *in place of* importing a mean-value theorem plus
  an adaptation to lattice point sums (cf. ray-divisor in
  "Pair correlation of quadratic sequences and diagonal forms").
* `Level.avoid`: bound on exceptions lacking a prime factor in a band.

Outline:

* For crude moments of the divisor function (on some part of our integer),
  charge to divisibility by an integer that lies within our level but
  still controls the divisor count.
* To model the pattern of prime factors up to a cutoff, just compare to
  independence via multilinear expansion. At not too high degrees,
  this works because each term just tests divisibility by a product of
  primes (within our level). At high degrees: rare events, controlled
  by the moment bounds. We get errors smaller than all powers of log
  (`Level.transfer`).
* For mean Δ we then use the score bound from the independent model
  along with the crude moments. Roughly, in bounding Δ^k one pays for
  k-1 factors of score; remainder in the bound costs at most a fixed
  power of log independent of k in expectation. Hölder and taking
  k large yield the result (here implemented using price comparisons).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.KT

open Finset Real Ultra
open scoped BigOperators

/-! ## Hit sets and divisibility frequencies -/

def hit (s : Finset ℕ) (n : ℕ) : Finset ℕ :=
  s ∩ n.primeFactors

/-- Size of the power set of the hit set (primes in s dividing n). -/
def size (s : Finset ℕ) (n : ℕ) : ℝ :=
  2 ^ #(hit s n)

theorem one_le_size (s : Finset ℕ) (n : ℕ) : 1 ≤ size s n :=
  one_le_pow₀ (by norm_num)

theorem hit_subset (s : Finset ℕ) (n : ℕ) : hit s n ⊆ s :=
  inter_subset_left

theorem hit_primeSet (s : Finset ℕ) (n : ℕ) : PrimeSet (hit s n) :=
  (factors n).sub inter_subset_right

theorem tau_hit (s : Finset ℕ) (n : ℕ) : tau (num (hit s n)) = size s n :=
  (hit_primeSet s n).tau_num

theorem PrimeSet.subset_hit {s t : Finset ℕ} (hs : PrimeSet s) {n : ℕ} (hn : n ≠ 0) :
    t ⊆ hit s n ↔ t ⊆ s ∧ num t ∣ n := by
  rw [hit, subset_inter_iff]
  exact and_congr_right fun ht => ((hs.sub ht).num_dvd_iff hn).symm

variable {α : Type*} {β : Type*}

/-- Frequency of divisibility in the finite sample. -/
def freq (u : Finset α) (f : α → ℕ) (d : ℕ) : ℝ :=
  𝔼 i ∈ u, if d ∣ f i then 1 else 0

theorem freq_eq (u : Finset α) (f : α → ℕ) (d : ℕ) :
    freq u f d = #{i ∈ u | d ∣ f i} / (#u:ℝ) := by
  rw [freq, expect_eq_sum_div_card, sum_boole]

theorem freq_nn (u : Finset α) (f : α → ℕ) (d : ℕ) : 0 ≤ freq u f d := by
  rw [freq_eq]
  positivity

section

variable {u : Finset α} {f : α → ℕ}

theorem sum_weight_freq (u : Finset α) (f : α → ℕ)
    (s : Finset β) (d : β → ℕ) (w : β → ℝ) :
    ∑ j ∈ s, w j * freq u f (d j) =
      𝔼 i ∈ u, ∑ j ∈ s with d j ∣ f i, w j := by
  simp [freq, mul_expect, sum_filter, expect_sum_comm]

theorem charge_freq {cost : α → ℝ} (s : Finset β) (d : β → ℕ) (w : β → ℝ)
    (nn : ∀ j ∈ s, 0 ≤ w j)
    (h : ∀ i ∈ u, ∃ j ∈ s, d j ∣ f i ∧ cost i ≤ w j) :
    𝔼 i ∈ u, cost i ≤ ∑ j ∈ s, w j * freq u f (d j) := by
  rw [sum_weight_freq]
  apply expect_le_expect
  intro i hi
  obtain ⟨j,hj,dvd,le⟩ := h i hi
  exact le.trans (single_le_sum (fun _ h => nn _ (mem_filter.mp h).1)
    (mem_filter.mpr ⟨hj,dvd⟩))

theorem sum_hit {s : Finset ℕ} (hs : PrimeSet s) (hne : ∀ i ∈ u, f i ≠ 0)
    (w : Finset ℕ → ℝ) :
    𝔼 i ∈ u, ∑ t ∈ (hit s (f i)).powerset, w t =
      ∑ t ∈ s.powerset, w t * freq u f (num t) := by
  rw [sum_weight_freq]
  apply expect_congr rfl
  intro i hi
  congr 1
  ext
  simp [hs.subset_hit (hne i hi)]

end

/-! ## Crude moment bounds -/

section

variable {u : Finset α} {f : α → ℕ} {H : ℝ} {k : ℕ}

/-- Internal hypotheses for the crude moment bounds. -/
structure BasicSample (u : Finset α) (f : α → ℕ) (H : ℝ) (k : ℕ) : Prop where
  one : 1 ≤ H
  bound : ∀ i ∈ u, f i ∈ upto (H^k)
  freq_le : ∀ d ∈ upto (H^2), freq u f d ≤ 2 * (d:ℝ)⁻¹

theorem BasicSample.square_moment (h : BasicSample u f H k) (r : ℕ) :
    𝔼 i ∈ u, tau (squareRoot (f i)) ^ r ≤
      (2^(k*r) * 2) * ∑ d ∈ upto H, tau d ^ (k*r) / (d:ℝ)^2 := by
  apply le_trans (charge_freq (f := f) (upto H) (fun d => d^2)
    (fun d => (2 * tau d)^(k*r)) (by intros; positivity) ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hd,le⟩ := mem_upto.mp hd
    have he : d^2 ∈ upto (H^2) :=
      mem_upto.mpr ⟨by positivity, by push_cast; gcongr⟩
    refine (mul_le_mul_of_nonneg_left (h.freq_le _ he) (by positivity)).trans ?_
    rw [mul_pow, Nat.cast_pow, div_eq_mul_inv]
    exact le_of_eq (by ring)
  · intro i hi
    obtain ⟨hne,le⟩ := mem_upto.mp (upto_dvd (h.bound i hi) (squareRoot_dvd _))
    obtain ⟨d,hd,hd',hh⟩ := small_divisor h.one hne le
    exact ⟨d, mem_upto.mpr ⟨ne_zero_of_dvd_ne_zero hne hd, hd'⟩,
      (pow_dvd_pow_of_dvd hd 2).trans (sq_squareRoot_dvd _),
      by rw [pow_mul]; gcongr⟩

theorem BasicSample.hit_moment (h : BasicSample u f H k) (r : ℕ) {s : Finset ℕ} (hs : PrimeSet s) :
    𝔼 i ∈ u, size s (f i) ^ r ≤ (2^(k*r) * 2) * euler s ^ (2^(k*r) : ℕ) := by
  apply le_trans (charge_freq (f := f) {t ∈ s.powerset | num t ≤ H} num
    (fun t => (2 * (2:ℝ)^#t)^(k*r)) (by intros; positivity) ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (powerset_sum s _) (by positivity))
    rw [sum_filter, mul_sum]
    apply sum_le_sum
    intro t ht
    split
    swap; · positivity
    rename_i le
    have he : num t ∈ upto (H^2) :=
      mem_upto.mpr ⟨(hs.sub (mem_powerset.mp ht)).num_ne,
        le.trans (le_self_pow₀ h.one (by decide))⟩
    refine (mul_le_mul_of_nonneg_left (h.freq_le _ he) (by positivity)).trans ?_
    push_cast
    exact le_of_eq (by ring)
  · intro i hi
    have hi' := h.bound i hi
    have dvd : num (hit s (f i)) ∣ f i :=
      ((hs.subset_hit (mem_upto.mp hi').1).mp Subset.rfl).2
    obtain ⟨hne,le⟩ := mem_upto.mp (upto_dvd hi' dvd)
    obtain ⟨d,hd,hd',hh⟩ := small_divisor h.one hne le
    have hdv := Nat.mem_divisors.mpr ⟨hd,hne⟩
    rw [(hit_primeSet _ _).divisors_num] at hdv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hdv
    have sub := (mem_powerset.mp ht).trans (hit_subset _ _)
    refine ⟨t,mem_filter.mpr ⟨mem_powerset.mpr sub, hd'⟩, hd.trans dvd, ?_⟩
    rw [← tau_hit, ← (hs.sub sub).tau_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hh r

end

/-! ## External form of the sample requirements -/

/-- Sequence of samples of polynomially bounded positive integers
with a level of distribution. -/
structure Level (N : Fam ℝ) (u : Fam (Finset α)) (f : Fam (α → ℕ)) : Prop where
  large : Large N
  ne : Ev (∀ i ∈ u, f i ≠ 0)
  poly : ∀ i : Fam α, Ev (i ∈ u) → ↑(f i) ≪[power N] 1
  equi : ∀ d : Fam ℕ, Ev (d ≠ 0) → ↑d ≪[subpower N] 1 →
    freq u f d - (d:ℝ)⁻¹ ≪≪[subpower N] 1

variable {N : Fam ℝ} {u : Fam (Finset α)} {f : Fam (α → ℕ)}

theorem Level.nonempty (h : Level N u f) : Ev u.Nonempty := by
  have close := h.equi 1 (always one_ne_zero) (by price)
  simp only [Nat.cast_one, inv_one] at close
  filter_upwards [close.lt] with i hi
  by_contra hu
  rw [not_nonempty_iff_eq_empty.mp hu] at hi
  simp [freq] at hi

theorem Level.max_poly (h : Level N u f) : ↑(u.sup f) ≪[power N] 1 := by
  obtain ⟨i,hi⟩ := ev_exists.mp (h.nonempty.mono fun _ hu => u.exists_mem_eq_sup hu f)
  rw [ev_and] at hi
  exact (Price.of_eq (hi.2.mono fun _ he => congrArg Nat.cast he)).trans (h.poly i hi.1)

theorem Level.height (h : Level N u f) :
    ∃ b : ℝ, 0 < b ∧ Ev (∀ i ∈ u, f i ≤ N ^ b) := by
  obtain ⟨b,hb,hb'⟩ := (price_power h.large).mp h.max_poly
  refine ⟨b,hb,?_⟩
  filter_upwards [hb'] with t ht i hi
  exact (Nat.cast_le.mpr (le_sup hi)).trans (by simpa using ht)

theorem Level.basic (h : Level N u f) :
    ∃ k : ℕ, ∃ H : Fam ℝ, Ev (BasicSample u f H k) := by
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℝ, 0 < a ∧
      Ev (∀ d ∈ upto ((N^a)^2), freq u f d ≤ 2 * (d:ℝ)⁻¹) := by
    apply underspill_power h.large (p := fun H => ∀ d ∈ upto (H^2),
      freq u f d ≤ 2 * (d:ℝ)⁻¹)
    intro H gap
    refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ?_
    simp only [mem_upto, ev_and] at hd
    have small : ↑d ≪[subpower N] 1 := by price [gap,hd.2]
    have le : Ev (freq u f d - (d:ℝ)⁻¹ ≤ (d:ℝ)⁻¹) := by
      price [small, cast_one_le hd.1, h.equi d hd.1 small]
    exact le.mono fun _ hi => by linarith
  obtain ⟨k,hk,hk'⟩ := pow_amplify h.large h.max_poly
    (show 1 ≪≪[subpower N] N ^ a by price [h.large] scale [ha])
  refine ⟨k,N ^ a,?_⟩
  have one : Ev (1 ≤ N ^ a) := by price [h.large] scale [ha]
  have le : Ev (u.sup f ≤ (N^a)^k) := by price [hk',one]
  filter_upwards [one,le,h.ne,ha'] with t hv hl hn hf
  exact ⟨hv, fun i hi => mem_upto.mpr
    ⟨hn i hi, (Nat.cast_le.mpr (le_sup hi)).trans hl⟩, hf⟩

theorem Level.square_moment (h : Level N u f) (r : ℕ) :
    𝔼 i ∈ u, tau (squareRoot (f i)) ^ r ≪[base] 1 := by
  obtain ⟨k,H,hH⟩ := h.basic
  obtain ⟨C,hC⟩ := tau_moment (k*r)
  apply price_via (2^(k*r) * 2 * C) _ (by price)
  exact price_of_nonneg (always (by intro; positivity)) (hH.mono fun _ hi =>
    (hi.square_moment r).trans (mul_le_mul_of_nonneg_left (hC _) (by positivity)))

variable {s : Fam (Finset ℕ)}

theorem size_nn (s : Finset ℕ) (n : ℕ) : 0 ≤ size s n :=
  zero_le_one.trans (one_le_size ..)

/-- Moments of the squarefree divisor count. In particular, for a polynomial
cutoff on the primes, we can take C to be power-of-log. -/
theorem Level.hit_moment (h : Level N u f) (r : ℕ) (hs : Ev (PrimeSet s))
    {C : Cut} (he : euler s ≪[C] 1) :
    𝔼 i ∈ u, size s (f i) ^ r ≪[C] 1 := by
  obtain ⟨k,H,hH⟩ := h.basic
  have le := (hH.and hs).mono fun _ hi => hi.1.hit_moment r hi.2
  exact (price_of_nonneg (always (expect_nonneg fun _ _ => pow_nonneg (size_nn ..) _))
    le).trans (by price [he.pow_bound (2^(k*r))])

/-! ## A cutoff for the independent model -/

theorem mertens {x : Fam ℝ} (hx : Ev (2 ≤ x)) :
    euler (primes x) ≍[base] log x := by
  obtain ⟨C,h⟩ := mertens_lower
  have hu : Ev (euler (primes x) ≤ 12*log x) := hx.mono fun _ hi => mertens_upper hi
  have hn : Ev (0 ≤ log x) := hx.mono fun _ hi => log_nonneg (by linarith)
  have hl : Ev (log x ≤ C * euler (primes x)) := hx.mono fun _ hi => h _ (by linarith)
  price [hu, hn, hl, always (one_le_euler (primes x))]

/-- Near-polynomial cutoff, but low enough to compare with independent
sampling for events involving order log-log many primes. -/
def cutoff (N : ℝ) : ℝ := exp (log N / log (log N) ^ 2)

theorem log_cutoff (N : ℝ) : log (cutoff N) = log N / log (log N) ^ 2 :=
  log_exp _

theorem cutoff_large (h : Large N) : Large (cutoff N) := by
  unfold cutoff
  exact Large.exp (by price [h.log.gap_log])

theorem cutoff_gap (h : Large N) : Gap (cutoff N) N := by
  apply (gap_logs (cutoff_large h) h).mpr
  price [always (log_cutoff N), h.log.gap_log]

theorem cutoff_logs (h : Large N) :
    log (cutoff N) ≍[subpower (log N)] log N := by
  price [always (log_cutoff N), h.log.gap_log]

theorem cutoff_euler (h : Large N) :
    euler (primes (cutoff N)) ≍[subpower (log N)] log N := by
  price [mertens ((cutoff_large h).ge 2), cutoff_logs h]

theorem euler_of_subset_cutoff (h : Large N) (hs : Ev (s ⊆ primes (cutoff N))) :
    euler s ≍[power (log N)] 1 := by
  have le : Ev (euler s ≤ euler (primes (cutoff N))) := hs.mono fun _ hi => euler_mono hi
  price [le, always (one_le_euler s), cutoff_euler h, h.log]

theorem primes_after_cutoff (h : Large N) {b : ℝ} (hb : 0 < b) :
    euler (primes (N ^ b) \ primes (cutoff N)) ≪[subpower (log N)] 1 := by
  have lt : Ev (cutoff N ≤ N^b) := by price [cutoff_gap h] scale [hb]
  have large : Large (N^b) := by price [h] scale [hb]
  have eq : Ev (euler (primes (N ^ b) \ primes (cutoff N)) * euler (primes (cutoff N)) =
      euler (primes (N ^ b))) := lt.mono fun _ hi => euler_sdiff (primes_mono hi)
  have l : Ev (log (N^b) = b * log N) := (h.gt 0).mono fun _ hi => log_rpow hi _
  price [eq, l, mertens (large.ge 2), cutoff_euler h, h.log]

/-- A product of primes up to the cutoff, with only polynomial-in-log
many divisors, is very small. -/
theorem small_num (h : Large N) (hs : Ev (s ⊆ primes (cutoff N)))
    (hsmall : 2 ^ #s ≪[power (log N)] 1) :
    ↑(num s) ≍[subpower N] 1 := by
  have ps : Ev (PrimeSet s) := hs.mono fun _ hi => (primes_primeSet _).sub hi
  have ne : Ev (num s ≠ 0) := ps.mono fun _ hi => hi.num_ne
  have size : ↑(#s) ≪[base] log (log N) := by
    have logs : log (2 ^ #s) ≪[base] log (log N) := log_price h.log
      ⟨hsmall, price_of_nonneg (always zero_le_one) (always (one_le_pow₀ (by norm_num)))⟩
    simp only [log_pow] at logs
    price [logs, log_pos (by norm_num : (1:ℝ) < 2)]
  apply (subpower_logs h).mpr
  refine ⟨ne.mono (fun _ hi => Nat.cast_ne_zero.mpr hi), ?_⟩
  have upper : Ev (0 ≤ log (num s) ∧ log (num s) ≤ #s * log (cutoff N)) := by
    filter_upwards [hs, ps, cast_one_le ne] with i hi ps hn
    refine ⟨log_nonneg hn, ?_⟩
    rw [ps.log_num, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp =>
      log_le_log (Nat.cast_pos.mpr (ps p hp).pos) (mem_primes.mp (hi hp)).2
  price [upper, size, h.log.gap_log, always (log_cutoff N)]

/-! ## Transfer estimate -/

private def weight (u : Finset α) (f : α → ℕ) (t : Finset ℕ) : ℝ :=
  7 ^ #t * (freq u f (num t) + (num t:ℝ)⁻¹)

private theorem weight_nn (u : Finset α) (f : α → ℕ) (t : Finset ℕ) :
    0 ≤ weight u f t :=
  mul_nonneg (by positivity) (add_nonneg (freq_nn ..) (by positivity))

private theorem weight_sum {u : Finset α} {f : α → ℕ} {s : Finset ℕ}
    (hne : ∀ i ∈ u, f i ≠ 0) (ps : PrimeSet s) :
    ∑ t ∈ s.powerset, weight u f t ≤
      (𝔼 i ∈ u, size s (f i) ^ 3) + euler s ^ 7 := by
  simp only [weight, mul_add, sum_add_distrib]
  apply add_le_add
  · rw [← sum_hit ps hne]
    apply le_of_eq
    exact expect_congr rfl fun _ _ => by
      rw [powerset_pow, size, ← pow_mul, mul_comm, pow_mul]
      norm_num
  · simpa using powerset_sum s 7

private theorem transfer_term (h : Level N u f)
    (hs : Ev (s ⊆ primes (cutoff N)))
    {a : Fam ℝ} (ha : Ev (|a| ≤ 3 ^ #s)) :
    a * (freq u f (num s) - (num s:ℝ)⁻¹) ≪≪[power (log N)] weight u f s := by
  have ne : Ev (num s ≠ 0) :=
    hs.mono fun _ hi => ((primes_primeSet _).sub hi).num_ne
  have hf := always (freq_nn u f (num s))
  have hd := cast_one_le ne
  have hpow : Ev ((3:ℝ)^#s * 2^#s ≤ 7^#s) := always (by
    intro; rw [← mul_pow]; gcongr; norm_num)
  by_cases small : 2 ^ #s ≪[power (log N)] 1
  · have hn := small_num h.large hs small
    -- Full accuracy available
    price [ha, hd, hf, hn, h.equi (num s) ne hn.1, h.large.gap_log, hpow,
      always (show (1:ℝ) ≤ 2^#s from one_le_pow₀ (by norm_num))] unfold [weight]
  -- High degree: save an exponential by design of the weight
  price [ha, hd, hf, hpow, small] unfold [weight]

/-- Arbitrary test of the hit set up to the cutoff, bounded by `2^card`.
The difference in means is smaller than all powers of log. -/
theorem Level.transfer (h : Level N u f) (g : Fam (Finset ℕ → ℝ))
    (hs : Ev (s ⊆ primes (cutoff N)))
    (hg : Ev (∀ t ⊆ s, |g t| ≤ 2 ^ #t)) :
    (𝔼 i ∈ u, g (hit s (f i))) - mean s g ≪≪[power (log N)] 1 := by
  have ps : Ev (PrimeSet s) := hs.mono fun _ hi => (primes_primeSet _).sub hi
  apply saving_via (∑ t ∈ s.powerset, coeff g t * (freq u f (num t) - (num t:ℝ)⁻¹))
  · apply Price.of_eq
    filter_upwards [h.ne, ps] with i hi psi
    simp only [mul_sub, sum_sub_distrib, ← sum_hit psi hi, sum_coeff, mean]
  apply saving_sum (weight u f) (always fun _ _ => weight_nn ..) (by price)
  · have he := (euler_of_subset_cutoff h.large hs).1
    exact (price_of_nonneg (always (sum_nonneg fun _ _ => weight_nn ..))
      ((h.ne.and ps).mono fun _ hi => weight_sum hi.1 hi.2)).trans
      (by price [he, h.hit_moment 3 ps he])
  · intro t ht _
    simp only [mem_powerset] at ht
    exact transfer_term h ((ht.and hs).mono fun _ hi => hi.1.trans hi.2)
      ((hg.and ht).mono fun _ hi => coeff_bound _ _ fun v hv => hi.1 v (hv.trans hi.2))

/-! ## The mean Δ bound -/

theorem Level.score_moment (h : Level N u f) (r : ℕ) (hs : Ev (s ⊆ primes (cutoff N))) :
    𝔼 i ∈ u, score r (hit s (f i)) ≪[subpower (log N)] 1 := by
  apply price_of_sub_add (y := mean s (score r))
  · have tr := h.transfer (score r) hs (always fun t _ =>
      (abs_of_pos (score_pos r t)).trans_le (score_le r t))
    price [tr]
  obtain ⟨K,hK⟩ := mean_score r
  apply price_via (K * (1 + 2 * log (euler s)))
  · exact price_of_nonneg (always (mean_nonneg _ _ fun _ _ => (score_pos ..).le))
      (hs.mono fun _ hi => hK ((primes_primeSet _).sub hi))
  price [h.large.log.gap_log, log_price h.large.log (euler_of_subset_cutoff h.large hs)]

/-- Factor out the square part and the primes past the cutoff. -/
theorem delta_factor {n : ℕ} (hn : n ≠ 0) {b : ℝ} (hb : n ≤ b) (s : Finset ℕ) :
    delta n ≤ tau (squareRoot n)^2 *
      (size (primes b \ s) n * delta (num (hit s n))) := by
  have he : hit (primes b \ s) n = n.primeFactors \ hit s n := by
    ext p
    by_cases hp : p ∈ n.primeFactors
    · have hp' := factors_subset hb hp
      simp only [hit, mem_inter, mem_sdiff]
      simp [hp, hp', -mem_primes]
    · simp [hit, hp]
  have eq : num n.primeFactors = num (hit (primes b \ s) n) * num (hit s n) := by
    rw [he]
    exact (prod_sdiff inter_subset_right).symm
  have root_ne := ne_zero_of_dvd_ne_zero hn (sq_squareRoot_dvd n)
  apply (delta_dvd (mul_ne_zero root_ne (factors n).num_ne) (dvd_root_num hn)).trans
  rw [eq]
  apply (delta_mul ..).trans
  refine mul_le_mul ?_ ?_ (delta_nonneg _) (sq_nonneg _)
  · rw [pow_two, pow_two]
    exact tau_mul ..
  · simpa only [tau_hit] using delta_mul (num (hit (primes b \ s) n)) (num (hit s n))

theorem delta_power {n : ℕ} (hn : n ≠ 0) {b : ℝ} (hb : n ≤ b) (s : Finset ℕ)
    {k : ℕ} (hk : 0 < k) :
    delta n ^ k ≤ ((tau (squareRoot n) ^ k)^2 * size (primes b \ s) n ^ k) *
      (size s n * score (k-1) (hit s n) ^ k) := by
  apply (pow_le_pow_left₀ (delta_nonneg _) (delta_factor hn hb s) k).trans
  rw [← mul_assoc, mul_pow, mul_pow, pow_right_comm _ 2]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Nat.sub_add_cancel hk, size]
      using (hit_primeSet s n).delta_score (k-1))
    (mul_nonneg (sq_nonneg _) (pow_nonneg (size_nn ..) _))

private def bill (A : ℝ) (s t : Finset ℕ) (k n : ℕ) : ℝ :=
  score (k-1) (hit s n) +
    (size s n ^ 4 / A +
      ((size t n ^ k)^4 + (tau (squareRoot n) ^ k)^8))

private theorem bill_nn {A : ℝ} (hA : 0 ≤ A) (s t : Finset ℕ) (k n : ℕ) :
    0 ≤ bill A s t k n := by
  apply add_nonneg (score_pos ..).le
  positivity

private theorem bill_pays {n : Fam ℕ} {b A M : Fam ℝ} {k : ℕ} (hk : 0 < k)
    (hn : Ev (n ≠ 0)) (hb : Ev (n ≤ b)) (s : Fam (Finset ℕ))
    {C : Cut} (hA : Ev (0 < A)) (hM : A ≪≪[C] (M^k)^2) :
    delta n ≪≪[C] M * bill A s (primes b \ s) k n := by
  have upper := (hn.and hb).mono fun _ hi => delta_power hi.1 hi.2 s hk
  have score_est : Ev (0 < score (k-1) (hit s n) ∧ score (k-1) (hit s n) ≤ size s n) :=
    always ⟨score_pos .., score_le ..⟩
  have hk' : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  price [upper, always (delta_nonneg n), score_est, hA, hM] scale [hk'] unfold [bill]

/-- The mean Δ bound for arithmetic samples. -/
theorem Level.mean_delta (h : Level N u f) :
    𝔼 i ∈ u, delta (f i) ≪[subpower (log N)] 1 := by
  obtain ⟨b,hb,height⟩ := h.height
  let s : Fam (Finset ℕ) := primes (cutoff N)
  let t : Fam (Finset ℕ) := primes (N ^ b) \ s
  let C := subpower (log N)
  have hs : Ev (s ⊆ primes (cutoff N)) := always fun h => h
  have early := h.hit_moment 4 (always (primes_primeSet _)) (euler_of_subset_cutoff h.large hs).1
  obtain ⟨a,ha,ha'⟩ := widen_power h.large.log early
  let A : Fam ℝ := log N ^ a
  have hA : Ev (0 < A) := by price [h.large.log] unfold [A]
  let M : Fam ℝ := 𝔼 i ∈ u, delta (f i)
  by_contra hM
  change 1 ≪≪[C] M at hM
  have nn : Ev (0 ≤ M) := always (expect_nonneg fun _ _ => delta_nonneg _)
  have Ap : A ≪[power (log N)] 1 := by price [h.large.log] scale [ha] unfold [A]
  obtain ⟨k,hk,hk'⟩ := pow_amplify h.large.log Ap
    (show 1 ≪≪[C] M^2 from by price [hM])
  simp_rw [pow_right_comm _ 2 k] at hk'

  suffices 𝔼 i ∈ u, delta (f i) ≪≪[C] M from this (Price.refl _)
  apply saving_expect (fun i => M * bill A s t k (f i))
    ((nn.and hA).mono fun _ hh i _ => mul_nonneg hh.1 (bill_nn hh.2.le _ _ _ _)) hM.ne
  · have late := h.hit_moment (k*4) (always ((primes_primeSet _).sub sdiff_subset))
      (primes_after_cutoff h.large hb)
    simp only [← mul_expect, bill, expect_add_distrib, ← expect_div, ← pow_mul]
    price [ha', h.score_moment (k-1) hs, late, h.square_moment (k*8)]
      unfold [t,s,A,C]
  · intro i hi _
    exact bill_pays hk ((h.ne.and hi).mono fun _ hh => hh.1 _ hh.2)
      ((height.and hi).mono fun _ hh => hh.1 _ hh.2) s hA hk'

/-! ## Prime divisors on intermediate scales -/

/-- Stretched logarithmic scales. -/
def stretch (N a : ℝ) := exp (log N ^ a)

def band (N a b : ℝ) : Finset ℕ :=
  primes (stretch N b) \ primes (stretch N a)

theorem mem_band {N a b : ℝ} {p : ℕ} :
    p ∈ band N a b ↔ p.Prime ∧ stretch N a < p ∧ p ≤ stretch N b := by
  by_cases hp : p.Prime <;> simp [band, hp, and_comm]

theorem log_stretch (N a : ℝ) : log (stretch N a) = log N ^ a := log_exp _

variable {a b : ℝ}

theorem stretch_large (h : Large N) (ha : 0 < a) : Large (stretch N a) :=
  Large.exp (by price [h.log] scale [ha])

theorem log_gap_stretch (h : Large N) (ha : 0 < a) : Gap (log N) (stretch N a) :=
  (gap_logs h.log (stretch_large h ha)).mpr (by
    price [always (log_stretch N a), h.log.gap_log] scale [ha])

theorem stretch_gap (h : Large N) (ha : 0 < a) (hab : a < b) :
    Gap (stretch N a) (stretch N b) :=
  (gap_logs (stretch_large h ha) (stretch_large h (ha.trans hab))).mpr (by
    price [always (log_stretch N a), always (log_stretch N b), h.log] scale [hab])

theorem stretch_gap_cutoff (h : Large N) (ha : 0 < a) (ha' : a < 1) :
    Gap (stretch N a) (cutoff N) :=
  (gap_logs (stretch_large h ha) (cutoff_large h)).mpr (by
    price [always (log_stretch N a), cutoff_logs h, h.log] scale [ha'])

theorem euler_stretch (h : Large N) (ha : 0 < a) :
    euler (primes (stretch N a)) ≍[base] log N ^ a := by
  simpa only [log_stretch] using mertens ((stretch_large h ha).ge 2)

theorem euler_band (h : Large N) (ha : 0 < a) (hab : a < b) :
    euler (band N a b) ≍[base] log N ^ (b-a) := by
  have le : Ev (stretch N a ≤ stretch N b) := by price [stretch_gap h ha hab]
  price [le.mono (fun _ hi => euler_sdiff (primes_mono hi)),
    euler_stretch h ha, euler_stretch h (ha.trans hab), h.log] unfold [band]

/-- Count samples with no prime divisor in a band. -/
theorem Level.avoid (h : Level N u f) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ↑(#{i ∈ u | hit (band N a b) (f i) = ∅}) * log N ^ (b-a) ≪[base] ↑(#u) := by
  let g (t : Finset ℕ) : ℝ := if t = ∅ then 1 else 0
  have g0 (t) : 0 ≤ g t := by unfold g; split <;> norm_num
  let s : Fam (Finset ℕ) := band N a b
  have le : Ev (stretch N b ≤ cutoff N) := by price [stretch_gap_cutoff h.large (ha.trans hab) hb]
  have sub : Ev (s ⊆ primes (cutoff N)) :=
    le.mono fun _ hi => sdiff_subset.trans (primes_mono hi)
  have model : Ev (0 ≤ mean s g ∧ mean s g * euler s ≤ 1) :=
    sub.mono fun _ hi =>
      ⟨mean_nonneg _ _ fun t _ => g0 t, ((primes_primeSet _).sub hi).mean_zero⟩
  have tr := h.transfer g sub (always fun t _ => by
    unfold g; split
    · simpa using one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := #t)
    · simp)
  have cmp : 𝔼 i ∈ u, g (hit s (f i)) ≪[base] (euler s)⁻¹ := by
    apply price_of_sub_add (y := mean s g)
    · price [tr, euler_of_subset_cutoff h.large sub]
    · price [model, always (one_le_euler s)]
  have eq : Ev (#u * (𝔼 i ∈ u, g (hit s (f i))) = #{i ∈ u | hit s (f i) = ∅}) :=
    always (by simp [g])
  price [cmp, eq, euler_band h.large ha hab] unfold [s]

private theorem upto_error (x : ℝ) (hx : 1 ≤ x) (d : ℕ) (hd : d ≠ 0) :
    |freq (upto x) id d - (d:ℝ)⁻¹| ≤ 1 / (⌊x⌋₊:ℝ) := by
  have hf : 0 < (⌊x⌋₊:ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)
  rw [freq_eq]
  simp only [id_eq]
  rw [card_upto_dvd _ hd, card_upto,
    le_div_iff₀ hf, ← abs_of_pos hf, ← abs_mul]
  rw [abs_of_pos hf, sub_mul, div_mul_cancel₀ _ hf.ne']
  have hi : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd))
  have h0 : 0 ≤ (d:ℝ)⁻¹ := by positivity
  rw [abs_le, div_eq_mul_inv]
  constructor
  · linarith [Nat.lt_floor_add_one (x * (d:ℝ)⁻¹),
      mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans hx)) h0]
  · linarith [Nat.floor_le (show 0 ≤ x * (d:ℝ)⁻¹ by positivity),
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le h0]

theorem level_upto (h : Large N) {x : Fam ℝ} (hx : Ev (1 ≤ x))
    (small : x ≪[power N] 1) (big : 1 ≪≪[subpower N] x) :
    Level N (upto x) id where
  large := h
  ne := always fun _ hi => (mem_upto.mp hi).1
  poly i hi := by
    have hu : Ev ((i:ℝ) ≤ x) := hi.mono fun _ hm => (mem_upto.mp hm).2
    change ↑i ≪[power N] 1
    price [hu,small]
  equi d hd _ := by
    price [(hx.and hd).mono (fun _ hi => upto_error x hi.1 d hi.2),
      comparable_floor hx, big]

/-! ## Other consequences -/

/-- Individual divisor bound. -/
theorem tau_price (h : Large N) {n : Fam ℕ} (hn : ↑n ≪[power N] 1) :
    tau n ≪[subpower N] 1 := by
  apply price_by_powers h ((n:ℝ)^2) (by price [hn])
  intro k hk
  obtain ⟨C,hC⟩ := tau_pow_bound k
  have le : Ev (0 ≤ tau n ^ k ∧ tau n ^ k ≤ C * (n:ℝ)^2) := by
    apply always
    intro
    refine ⟨by positivity, ?_⟩
    by_cases he : n = 0
    · simp [he, tau, hk.ne']
    · exact hC _ he
  price [le]

theorem factors_price (h : Large N) {n : Fam ℕ} (hne : Ev (n ≠ 0)) (hn : ↑n ≪[power N] 1) :
    ↑(#n.primeFactors) ≪[base] log N := by
  have cmp : ↑n ≍[power N] 1 := by price [hn, cast_one_le hne]
  price [hne.mono (fun _ hi => card_factors hi), log_price h cmp]

theorem Level.sum_delta (h : Level N u f) :
    ∑ i ∈ u, delta (f i) ≪[subpower (log N)] ↑(#u) := by
  price [always (card_mul_expect u (fun i => delta (f i))), h.mean_delta]

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.KT
