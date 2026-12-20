module

public import OAI.NumberTheory.ShaAV.Seed.Stages

/-!
# Asymptotics for Requests
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open Real Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness

lemma eventual_nat (g c : ℕ) : ∀ᶠ u in largeV g, c ≤ u.Y :=
  ParamV.tendsto_Y.eventually (eventually_ge_atTop c)

lemma eventual_real (g : ℕ) (c : ℝ) : ∀ᶠ u in largeV g, c ≤ u.Y :=
  (tendsto_natCast_atTop_atTop.comp ParamV.tendsto_Y).eventually (eventually_ge_atTop c)

/-- Sufficient conditions on the exceptional set for scalar divisions. -/
def Safe (X : AV) (S : Finset Nat.Primes) : Prop :=
  ∀ q ∉ S, (∀ e : Pad q, X.slack (.fin e) = 1) ∧ (∀ u : ParamV, ¬q.val ∣ u.D)

lemma safe (X : AV) : ∃ S₀, ∀ S : Finset Nat.Primes, S₀ ⊆ S → Safe X S := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have e := mem_cofinite.mp X.slack.cofinite
  refine ⟨insert p e.toFinset, fun S hs q hq => ⟨?_, ?_⟩⟩
  · by_contra hh
    exact hq (hs (Finset.mem_insert_of_mem (e.mem_toFinset.mpr hh)))
  intro u
  rw [u.D_dyadic]
  intro h
  have eq : q = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp
    (q.prop.dvd_of_dvd_pow h))
  exact hq (hs (Finset.mem_insert.mpr (.inl eq)))

variable {X : AV} {F : Amb} {d : X.Defined F} {S : Finset Nat.Primes}
variable {u : ParamV} {p : Nat.Primes} {M : ℕ} {T : Twist (X.auto d)}

lemma p_large (hp : u.P ≤ log p.val) : u.Y ≤ p.val := by money

lemma Input.money {C : ℝ} (h : Input S u p M T) (hc : C ≤ u.Y) :
    C * (1 + log M)^2 ≤ u.P ^ 207 := by
  money only [hc, h.logM, h.ple, p.prop.pos]

lemma Input.height {r : ℝ} (h : Input S u p M T)
    (hr : (M : ℝ)^2 * r ≤ u.P ^ 207) : r ≤ ((u.D : ℝ) ^ 2)⁻¹ := by
  money only [hr, h.low, h.ple]

lemma log_grid (u : ParamV) :
    log (u.D ^ ((2 * u.dim)^2) : ℕ) ≤ stepCost u := by
  rw [Nat.cast_pow, log_pow]
  money

lemma log_division (u : ParamV) :
    log (u.D ^ (2 * u.dim) : ℕ) ≤ stepCost u := by
  rw [Nat.cast_pow, log_pow]
  money

lemma log_size (u : ParamV) {c : ℕ} (hc : c ≤ u.Y) :
    log ((ell u * u.D + 2)^c : ℕ) < u.P := by
  rw [Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_mul]
  money

lemma p_larger (hp : u.P ≤ log p.val) {c : ℕ} (hc : c ≤ u.Y) :
    (ell u + 2)^c < p.val := by
  refine lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ u.D_pos) _) _) ?_
  by_contra! hn
  exact (log_size u hc).not_ge (hp.trans
    (log_le_log (Nat.cast_pos.mpr p.prop.pos) (Nat.cast_le.mpr hn)))

lemma Input.for_span (h : Input S u p M T) {c : ℕ} (hc : c ≤ u.Y) :
    T.Hard (((ell u : ℝ) * u.D + 2)^c) := by
  intro x s hs
  refine le_trans ?_ (h.hard x s hs)
  have lo := log_size u hc
  push_cast at lo
  rw [← log_le_iff_le_exp (by positivity)]
  exact lo.le.trans (by money only)

lemma cost_bound (hp : log p.val ≤ 2 * u.P) :
    log p.val * ((ordSw u : ℝ) / ell u) ^ (u.dim + 1) ≤ 2 := by
  grw [hp]
  rw [mul_assoc, cost_identity, mul_one]

end SAV.Approx
