module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.Theta
import OAI.NumberTheory.Langlands.Witt.Untilt.UntiltClosed
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-!
# Approaching a tag

For dictionary at tag limits. If tags converge through ideals mod every depth,
we can choose generators converging in all-digit depth. This also applies to
convergence in q when using the standard tags p−[q]; the generators may be
nonstandard tags.

In fact at each tag we can choose such a generator matching the target through
every depth where the target ideal contains its ideal.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tag

open ArithmeticGeometry.Langlands Langlands

open Langlands.Witt Filter Topology

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p] [CompleteSpace K]
  {s : ℝ}

local notation "A" => WittVector p (unitBall K)
local notation "J" => Witt.bracket p K
local notation "teich" => WittVector.teichmuller p
local notation "ev(" t ")" => Untilt.eval (primitive t)

private lemma approach_eval {x : A} (hx : x ∈ J s) (t : Tag p K) :
    ‖ev(t) x‖ ≤ pRad p s := by
  change ‖(ev(t) x : Untilt t.primitive)‖ ≤ _
  rw [← theta_of]
  refine (norm_theta_le _ _).trans (WB.norm_le.mpr fun i => ?_)
  rw [WB.digit_of]
  exact mem_bracket.mp hx i

private lemma lp (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

omit [CompleteSpace K] in
private lemma shallow (t y : Tag p K) :
    ∃ d : ℝ, 0 < d ∧ t.α - p ∈ J d ∧ y.α - p ∈ J d := by
  obtain ⟨r, hr, ht⟩ := t.deep
  obtain ⟨s, hs, hy⟩ := y.deep
  exact ⟨_, lt_min (div_pos hr (lp p)) (div_pos hs (lp p)),
    bracket_anti (min_le_left ..) ht, bracket_anti (min_le_right ..) hy⟩

-- Divide the second generator y by t's generator, with Teich remainder
-- (using t's untilt). The remainder matches the depth of y evaluated
-- in that untilt. The quotient must be a unit: work modulo a small depth,
-- where both generators equal p.
private lemma deepest [IsAlgClosed K] (t y : Tag p K) :
    ∃ z : Tag p K, Associated y.α z.α ∧
      ∀ s, ‖ev(t) y.α‖ ≤ pRad p s → z.α - t.α ∈ J s := by
  obtain ⟨d, hd, ht, hy⟩ := shallow t y
  have hθ : ‖ev(t) y.α‖ ≤ pRad p d := by
    have he := sub_mem hy ht
    rw [sub_sub_sub_cancel_right] at he
    have := approach_eval he t
    rwa [map_sub, Untilt.eval_self, sub_zero] at this
  obtain ⟨q, hq⟩ := Untilt.exists_eval_teichmuller t.primitive (ev(t) y.α)
  have hp : ev(t) (y.α - teich q) = 0 := by rw [map_sub, hq, sub_self]
  obtain ⟨a, ha⟩ := (Untilt.eval_eq_zero ..).mp hp
  have h (s) (hs : ‖ev(t) y.α‖ ≤ pRad p s) : y.α - t.α * a ∈ J s := by
    rw [← ha, sub_sub_cancel, teichmuller_mem_bracket, Deep,
        ← Untilt.norm_eval_teichmuller t.primitive, hq]
    exact hs
  have ha1 : a - 1 ∈ J d := by
    rw [← p_mul_mem_bracket, mul_sub, mul_one]
    convert sub_mem (sub_mem hy (h d hθ)) (Ideal.mul_mem_right a _ ht) using 1
    ring
  have un := Ideal.mem_jacobson_bot.mp (bracket_le_jacobson hd ha1) 1
  rw [mul_one, sub_add_cancel] at un
  obtain ⟨u, rfl⟩ := un
  have hz (s) (hs : ‖ev(t) y.α‖ ≤ pRad p s) :
      y.α * ↑u⁻¹ - t.α ∈ J s := by
    have := Ideal.mul_mem_right (↑u⁻¹) _ (h s hs)
    rwa [sub_mul, mul_assoc, Units.mul_inv, mul_one] at this
  refine ⟨⟨_, d * Real.log p, mul_pos hd (lp p), ?_⟩, ⟨u⁻¹, rfl⟩, hz⟩
  rw [Tags.integralDepth, mul_div_cancel_right₀ _ (lp p).ne']
  simpa only [sub_add_sub_cancel] using add_mem (hz d hθ) ht

/-- A generator with matching depth whenever the ideal lies in the target ideal
modulo that depth. -/
public lemma match_ideal [IsAlgClosed K] (t y : Tag p K) :
    ∃ z : Tag p K, Associated y.α z.α ∧
      ∀ d : ℝ, (∃ a, y.α - t.α * a ∈ Tags.integralDepth p K d) →
        z.α - t.α ∈ Tags.integralDepth p K d := by
  obtain ⟨z, e, hz⟩ := deepest t y
  refine ⟨z, e, fun d ⟨a, ha⟩ => hz _ ?_⟩
  have := approach_eval ha t
  rwa [map_sub, map_mul, Untilt.eval_self, zero_mul, sub_zero] at this

omit [CompleteSpace K] in
/-- For standard tags, q-convergence gives this approach via ideals. -/
public lemma approach_ideal (q : unitBall K) (hq : ‖q‖ < 1) (d : ℝ) :
    ∀ᶠ r : unitBall K in 𝓝 q,
      ∃ a : A, (p - teich r) - (p - teich q) * a ∈ Tags.integralDepth p K d := by
  let s := d / Real.log p
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pRad_pos p s) hq
  have small : teich q ^ n ∈ J s := by
    rw [← map_pow, teichmuller_mem_bracket, Deep, norm_pow]
    exact hn.le
  -- Mod depth + (p−[q]), p^n vanishes. Only need n digits of [r].
  have dig (i : ℕ) : ∀ᶠ r : unitBall K in 𝓝 q, Deep p ((teich q - teich r).digit i) s := by
    let b := s * ((p ^ i : ℕ) : ℝ)
    refine Metric.eventually_nhds_iff.mpr ⟨_, pRad_pos p b, fun r hr => ?_⟩
    rw [dist_comm, dist_eq_norm_sub] at hr
    have hall : ∀ k, Deep p ((teich q - teich r).coeff k) b := by
      rw [← coeff_deep_congr]
      rintro (_ | k)
      · simpa using (show Deep p (q - r) b from hr.le)
      · simp
    exact (digit_deep_iff_coeff ..).mpr (hall i)
  filter_upwards [eventually_all.mpr (fun i : Fin n => dig i)] with r hr
  obtain ⟨y, hy⟩ := (exists_sub_pow_mem_bracket s (teich q - teich r) n).mpr
    (fun i h => hr ⟨i, h⟩)
  obtain ⟨b, hb⟩ := sub_dvd_pow_sub_pow (p : A) (teich q) n
  refine ⟨1 + b * y, ?_⟩
  rw [mul_add, mul_one, ← mul_assoc, ← hb]
  change _ ∈ J s
  convert add_mem hy (Ideal.mul_mem_right y _ small) using 1
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Tag

