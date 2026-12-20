module

public import OAI.NumberTheory.ShaFiniteness.Spec.Cube
public import OAI.NumberTheory.ShaFiniteness.Twist.Approx
public import OAI.NumberTheory.ShaFiniteness.Descent.Class
import Mathlib.NumberTheory.Bertrand

/-!
# Synchronizing the scale with the period
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


open OAI.NumberTheory.RankCircuits EC Real Filter

variable {E : Geo} {u : Param}

structure Timing (S : Finset Nat.Primes) (u : Param) (p : Nat.Primes) (m : ℕ) : Prop where
  clean : p ∉ S
  low : u.P ≤ log p.val
  high : log p.val ≤ 2 * u.P
  ple : p.val ≤ m
  lo : u.P ^ 101 ≤ log m
  hi : log m ≤ u.P ^ 103

lemma Timing.input {S p m} (s : Timing S u p m)
    (T : Twist E) (h : T.period = m) (k : T.Killed m) (i : Requests u) :
    Seed.Input E S u p m (T.scale (scale i)) where
  clean := s.clean
  low := s.low
  high := s.high
  ple := s.ple
  logM := s.hi
  killed := k.scale _
  hard := by
    apply Twist.hard
    have := h ▸ T.period_le_scale (scale_bounds i).1
    have hsc : (scale i).natAbs < 2^u.d := by
      exact_mod_cast (Int.natCast_natAbs (scale i)).trans_lt (scale_bounds i).2
    have hm : 0 < m := p.prop.pos.trans_le s.ple
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^u.d by positivity)
    refine le_trans (b := (m:ℝ)) ?_ ?_
    · money only [hm, s.lo]
    exact_mod_cast this.trans (Nat.mul_le_mul_right _ hsc.le)

private lemma dyadic {P : Param → Prop} (h : ∀ᶠ u in large, P u) :
    ∀ᶠ m : ℕ in atTop, ∃ u, P u ∧ u.P ^ 101 ≤ log m ∧ log m ≤ u.P ^ 103 := by
  let f (m : ℕ) := log (log m) / (10200 * log 2)
  let t (m : ℕ) := ⌊f m⌋₊
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop atTop :=
    (tendsto_log_atTop.comp hlog).atTop_div_const (by positivity)
  have ht : Tendsto t atTop atTop := tendsto_nat_floor_atTop.comp hf
  filter_upwards [
    ht.eventually (eventually_comap.mp h),
    (tendsto_natCast_atTop_atTop.comp ht).eventually (eventually_ge_atTop (exp 1e100)),
    hf.eventually (eventually_ge_atTop 0),
    hlog.eventually (eventually_gt_atTop 0)
  ] with m hm hbig h0 hpos
  let u : Param := ⟨_, hbig⟩
  have hlo : u.t ≤ log (log m) / (10200 * log 2) := Nat.floor_le h0
  have hhi : log (log m) / (10200 * log 2) < u.t + 1 := Nat.lt_floor_add_one _
  refine ⟨u,hm u rfl,?_,?_⟩
  · money only [hlo, hpos]
  · money only [hhi]

private lemma pick_prime (u : Param) :
    ∃ p : Nat.Primes, u.P ≤ log p.val ∧ log p.val ≤ 2 * u.P := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul_eventually ⌈exp u.P⌉₊
    (by money only [Nat.le_ceil (exp u.P)])
  refine ⟨⟨p,hp⟩, show u.P ≤ log p from ?_, show log p ≤ _ from ?_⟩
  · money only [hlo,Nat.le_ceil (exp u.P)]
  · money only [hhi, hp.pos, Nat.ceil_lt_add_one (exp_pos u.P).le]

lemma timing (S : Finset Nat.Primes) {P : Param → Prop} (h : ∀ᶠ u in large, P u) :
    ∀ᶠ m in atTop, ∃ u, P u ∧ ∃ p, Timing S u p m := by
  have hout : ∀ᶠ u in large, ∀ p ∈ S, log p.val < u.P := by
    rw [eventually_all_finset]
    exact fun _ _ => Param.tendsto_P.eventually (eventually_gt_atTop _)
  filter_upwards [dyadic (h.and hout), eventually_gt_atTop 0] with m hm hpos
  obtain ⟨u,⟨hu,hout⟩,hl,hh⟩ := hm
  obtain ⟨p,hlo,hhi⟩ := pick_prime u
  exact ⟨u,hu,p,fun h => (hout p h).not_ge hlo,hlo,hhi,
    by money only [hpos,hhi,hl],hl,hh⟩

end OAI.NumberTheory.ShaFiniteness.Spec
