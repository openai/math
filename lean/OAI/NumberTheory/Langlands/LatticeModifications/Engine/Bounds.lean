module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.API
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Size margins

Three scales of room: little W clears fixed constants, B clears s,
shadow clears the polynomial scales incurred by logarithmic recursions.
The latter fits with arbitrary fixed powers to spare within the cap.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Analysis.Langlands

open Rates Real Filter

structure Bounds where
  p : Nat.Primes
  b : ℕ
  D : ℕ
  K : ℝ
  R : ℝ
  B : ℝ
  s : ℝ
  N : ℕ
  pad : ℕ
  W : ℝ
  shadow : ℝ
  kilo : 1 ≤ K
  wide : 10 * (2*b+1:ℝ) ≤ √(zoom p D)
  pad_ok : K + 2 + b ≤ pad
  tick : 1 ≤ N
  little : 10000 ≤ W
  clears : K ≤ W ∧ zoom p D ≤ W ∧ p.val ≤ W
  small : W ≤ s ^ (0.01:ℝ)
  one : 1 < s
  bulk : s ≤ B
  medium : B ≤ shadow
  dim : shadow ^ 100 ≤ cap s
  heat : (cap s) ^ 10 ≤ pot s 0.010
  sunrise : shadow * pot s 0.005 ≤ pot s 0.010
  twilight : pot s 0.040 * shadow ≤ body s
  range : N + N * log (zoom p D) ≤ R
  decays : B ^ 40 ≤ 2 ^ N
  tail : B ^ 40 ≤ exp (N/2)
  shear : (p.val:ℝ) ^ (pad * (8*N + 8)) ≤ shadow
  rows : ((2*b+2:ℝ)^(N+2)) ≤ shadow
  levels : 2*(N:ℝ)+4 ≤ s ^ (0.25:ℝ)
  delay : exp N ≤ shadow

private lemma smallLimits (K q x : ℝ) {e : ℝ} (he : 1 ≤ e) :
    ∀ᶠ s : ℝ in atTop,
      let W := s ^ (0.01:ℝ)
      let M := pot s 0.0001
      10000 ≤ W ∧ (K ≤ W ∧ q ≤ W ∧ x ≤ W) ∧ s ≤ s ^ e ∧ s ^ e ≤ M ∧
      M ^ 100 ≤ cap s ∧ cap s ^ 10 ≤ pot s 0.010 ∧
      M * pot s 0.005 ≤ pot s 0.010 ∧ pot s 0.040 * M ≤ body s := by
  apply Growth.atTopReal
  intro U _ hs
  simp only [eventually_and, body, cap, pot]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals growth [hs, he]

private lemma longLimits {e : ℝ} (he : 1 ≤ e) {x : ℝ} (hx : 1 ≤ x) (b pad : ℕ) :
    ∀ᶠ s : ℝ in atTop,
      let N := ⌊500 * e * log s⌋₊
      let M := pot s 0.0001
      1 ≤ N ∧ (s^e)^40 ≤ 2^N ∧ (s^e)^40 ≤ exp (N/2) ∧
      x ^ (pad * (8*N + 8)) ≤ M ∧ (2*b+2:ℝ)^(N+2) ≤ M ∧
      2*(N:ℝ)+4 ≤ s ^ (0.25:ℝ) ∧ exp N ≤ M := by
  apply Growth.atTopReal
  intro U _ hs
  simp only [eventually_and, pot]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals growth [hs, he, hx]

namespace Bounds
abbrev q (g : Bounds) : ℝ := zoom g.p g.D
end Bounds

/-- Suffices to provide service at any fixed bounds and all sufficiently fast
microscopes. -/
lemma api_of
    (H : ∀ {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c) (g : Bounds),
      ∀ᶠ m in comap Micro.M atTop, Service h g.p g.b g.D g.K g.R g.B g.s m) : API := by
  intro Leg _ c h p b D wide K hK e he
  have xp : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.prop.one_lt.le
  have xq := show 1 ≤ zoom p D from one_le_pow₀ xp
  have lq := log_nonneg xq
  have ne := zero_le_one.trans he
  refine ⟨500 * e * (1 + log (zoom p D)), one_le_mul_of_one_le_of_one_le
    (by linarith) (by linarith), ?_⟩
  let pad := ⌈K + 2 + b⌉₊
  filter_upwards [smallLimits K (zoom p D) p.val he, longLimits he xp b pad,
    eventually_gt_atTop 1] with s sm lm hs
  obtain ⟨a, d, f, j, k, r, sun, tw⟩ := sm
  obtain ⟨n, dec, tai, she, row, lev, del⟩ := lm
  refine H h ⟨p, b, D, K, _, _, s, _, pad, _, _, hK, wide, Nat.le_ceil _, n, a, d, le_rfl, hs,
    f, j, k, r, sun, tw, ?_, dec, tai, she, row, lev, del⟩
  rw [← mul_one_add, mul_right_comm (500*e)]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by have := log_nonneg hs.le; positivity))
    (by positivity)

lemma zoom_pos (p : Nat.Primes) (D : ℕ) : 0 < zoom p D := by
  have : 0 < p.val := p.prop.pos
  unfold zoom
  positivity

positivity_by zoom _ _ using zoom_pos

namespace Bounds

variable (g : Bounds)

lemma s_pos : 0 < g.s := zero_lt_one.trans g.one
lemma W_pos : 0 < g.W := lt_of_lt_of_le (by norm_num) g.little
lemma K_pos : 0 < g.K := zero_lt_one.trans_le g.kilo
lemma B_pos : 0 < g.B := g.s_pos.trans_le g.bulk
lemma N_pos : 0 < g.N := g.tick
lemma shadow_pos : 0 < g.shadow := g.B_pos.trans_le g.medium

positivity_by s _ using s_pos
positivity_by W _ using W_pos
positivity_by K _ using K_pos
positivity_by B _ using B_pos
positivity_by N _ using N_pos
positivity_by shadow _ using shadow_pos

lemma W_le_s : g.W ≤ g.s :=
  g.small.trans (rpow_le_self_of_one_le g.one.le (by norm_num))

lemma littleB : 10000 ≤ g.B := g.little.trans (g.W_le_s.trans g.bulk)

lemma wide' : 100*(2*g.b+1:ℝ) ≤ g.q := by
  rw [← sq_sqrt (show 0 ≤ g.q by exact (zoom_pos ..).le)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) g.wide 2)
  nlinarith

lemma q_large : 1 < g.q := by linarith [g.wide']

lemma log_pos : 0 < log g.q := Real.log_pos g.q_large

lemma span : g.N ≤ g.R :=
  (le_add_of_nonneg_right (mul_nonneg (by positivity) g.log_pos.le)).trans g.range

lemma slack :
    10000 ≤ g.W ∧ g.W ≤ g.B ∧ g.B ≤ g.shadow ∧ g.shadow ^ 100 ≤ cap g.s :=
  ⟨g.little, g.W_le_s.trans g.bulk, g.medium, g.dim⟩

lemma coins :
    1 ≤ g.K ∧ g.K ≤ g.W ∧ 1 < g.q ∧ g.q ≤ g.W ∧ (2*g.b:ℝ)+1 ≤ g.W :=
  ⟨g.kilo, g.clears.1, g.q_large, g.clears.2.1,
    le_trans (by linarith [g.wide'] : _ ≤ g.q) g.clears.2.1⟩

lemma mid :
    10000 ≤ g.W ∧ 1 < g.s ∧ g.W ≤ g.s ^ (0.01:ℝ) ∧ g.s ≤ g.B :=
  ⟨g.little, g.one, g.small, g.bulk⟩

end Bounds
end OAI.NumberTheory.Langlands.LatticeModifications.Engine
