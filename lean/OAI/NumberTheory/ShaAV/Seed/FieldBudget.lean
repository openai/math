module

public import OAI.NumberTheory.ShaAV.Seed.Schedule
public import OAI.NumberTheory.ShaFiniteness.Pad.API

/-!
# Field budget for the stages of one request

As in `ShaFiniteness.Seed.Prep` and `ShaFiniteness.Seed.Release`, we track
both the log root discriminant and the local different over the exceptional
set. We use crude explicit budgets rather than asymptotic notation. The
intermediate extensions (after the initial auxiliary field) all have only
power-of-P degree, so the bounds for the exceptional set stay very tight.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Real Module

variable {u : ParamV} {S : Finset Nat.Primes} {p : Nat.Primes}
variable {K L : Amb} [NumberField K] [NumberField L]

structure Budget (S : Finset Nat.Primes) (p : Nat.Primes) (d b e : ℝ)
    (K : Amb) [NumberField K] : Prop where
  unram : Unram K p
  logdeg : log (finrank ℚ K) ≤ d
  disc : rdLog K ≤ b
  exc : ∀ q ∈ S, ∀ e' : Pad q, localDiff K e' ≤ e

variable {d b e d' b' e' : ℝ}

lemma Budget.mono (h : Budget S p d b e K)
    (dd : d ≤ d') (bb : b ≤ b') (ee : e ≤ e') :
    Budget S p d' b' e' K :=
  ⟨h.unram, h.logdeg.trans dd, h.disc.trans bb, fun q hq v => (h.exc q hq v).trans ee⟩

lemma rd_le_ad (K : Amb) [NumberField K] : rdLog K ≤ adelicCost K :=
  le_add_of_nonneg_left (by positivity)

lemma Budget.cost (h : Budget S p d b e K) :
    adelicCost K ≤ 100 * (1 + d)^2 + b := by
  have hz : 0 ≤ log (finrank ℚ K) := log_nonneg (by exact_mod_cast finrank_pos)
  unfold adelicCost
  gcongr
  · exact h.logdeg
  · exact h.disc

/-- Increment large enough for log relative degrees. -/
@[money_unfold] def stepCost (u : ParamV) := u.L ^ (1.02 : ℝ)

def SmallPrimes (u : ParamV) (S : Finset Nat.Primes) :=
  S.card ≤ u.Y ∧ ∀ q ∈ S, log q.val ≤ stepCost u

section

variable [Pads] {n : ℕ}

lemma Budget.extend (h : Budget S p d b e K) (hs : SmallPrimes u S)
    (hkl : K ≤ L) (hdeg : finrank ℚ L ≤ n * finrank ℚ K) (hn : log n ≤ stepCost u)
    (hun : Unram L p) (hb : rdLog L ≤ b') :
    Budget S p (d + stepCost u) b' (e + 2 * stepCost u) L := by
  have hl : 0 < (finrank ℚ L : ℝ) := by exact_mod_cast finrank_pos
  have pos : 0 < (n : ℝ) * finrank ℚ K := lt_of_lt_of_le hl (by exact_mod_cast hdeg)
  refine ⟨hun, ?_, hb, ?_⟩
  · calc
      _ ≤ log ((n : ℝ) * finrank ℚ K) := log_le_log hl (by exact_mod_cast hdeg)
      _ = _ + _ := log_mul (left_ne_zero_of_mul pos.ne') (right_ne_zero_of_mul pos.ne')
      _ ≤ _ := by rw [add_comm]; exact add_le_add h.logdeg hn
  · intro q hq v
    apply (Pads.localDiff_extension v hkl hdeg).trans
    linarith only [h.exc q hq v, hs.2 q hq, hn]

lemma Budget.cheap (h : Budget S p d b e K) (hs : SmallPrimes u S) (hp : p ∉ S)
    (hkl : K ≤ L) (hdeg : finrank ℚ L ≤ n * finrank ℚ K) (hn : log n ≤ stepCost u)
    (hcheap : ∀ q ∉ S, ∀ v : Pad q, localDiff L v ≤ localDiff K v) :
    Budget S p (d + stepCost u) (b + u.Y * (2 * stepCost u)) (e + 2 * stepCost u) L := by
  apply h.extend hs hkl hdeg hn (Pads.unram_le (hcheap p hp) h.unram)
  refine (Pads.rdLog_le S (fun _ => 2 * stepCost u) ?_ hcheap).trans ?_
  · intro q hq v
    apply (Pads.localDiff_extension v hkl hdeg).trans
    linarith only [hs.2 q hq, hn]
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact add_le_add h.disc (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.1) (by money only))

end

abbrev StartBudget (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) :=
  Budget S p (u.P ^ 105) (u.P ^ 210) (u.L ^ (1.1 : ℝ))

abbrev RootBudget (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) :=
  Budget S p (u.P ^ 106) (u.P ^ 320) (u.L ^ (1.2 : ℝ))

abbrev EndBudget (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) :=
  Budget S p (u.P ^ 110) (u.P ^ 900) (u.L * √u.L)

lemma start_cost (h : StartBudget S u p K) : adelicCost K ≤ ell u :=
  h.cost.trans (by money only)

section

variable [Pads] {n : ℕ}

lemma start (hs : SmallPrimes u S) (hp : p ∉ S)
    (hu : Unram K p) (hc : adelicCost K ≤ u.P ^ 207)
    (he : ∀ q ∈ S, ∀ v : Pad q, localDiff K v ≤ u.Y)
    (hkl : K ≤ L) (hdeg : finrank ℚ L ≤ n * finrank ℚ K) (hn : log n ≤ stepCost u)
    (hcheap : ∀ q ∉ S, ∀ v : Pad q, localDiff L v ≤ localDiff K v) :
    StartBudget S u p L := by
  have aux : Budget S p (u.P ^ 104) (u.P ^ 207) u.Y K := by
    refine ⟨hu, ?_, (rd_le_ad _).trans hc, he⟩
    unfold adelicCost at hc
    money only [hc, rdLog_nonneg K]
  apply (aux.cheap hs hp hkl hdeg hn hcheap).mono <;> money only

lemma to_root (h : StartBudget S u p K) (hs : SmallPrimes u S)
    (hkl : K ≤ L) (hdeg : finrank ℚ L ≤ n * finrank ℚ K) (hn : log n ≤ stepCost u)
    (hun : Unram L p) (had : adelicCost L ≤ u.P ^ 320) :
    RootBudget S u p L :=
  (h.extend hs hkl hdeg hn hun ((rd_le_ad _).trans had)).mono
    (by money only) le_rfl (by money only)

lemma after_division (h : RootBudget S u p K) (hs : SmallPrimes u S) (hp : p ∉ S)
    (hkl : K ≤ L) (hdeg : finrank ℚ L ≤ n * finrank ℚ K) (hn : log n ≤ stepCost u)
    (hcheap : ∀ q ∉ S, ∀ v : Pad q, localDiff L v ≤ localDiff K v) :
    EndBudget S u p L := by
  apply (h.cheap hs hp hkl hdeg hn hcheap).mono <;> money only

end

lemma after_root (h : RootBudget S u p K) : EndBudget S u p K := by
  apply h.mono <;> money only

open Filter in
lemma eventually_small_primes (g : ℕ) (S : Finset Nat.Primes) :
    ∀ᶠ u in largeV g, SmallPrimes u S := by
  refine (ParamV.tendsto_Y.eventually (eventually_ge_atTop S.card)).and ?_
  refine (eventually_all_finset S).mpr ?_
  intro q _
  filter_upwards [ParamV.tendsto_L.eventually (eventually_ge_atTop (log q.val))] with u h
  exact h.trans (by money only)

end SAV.Approx
