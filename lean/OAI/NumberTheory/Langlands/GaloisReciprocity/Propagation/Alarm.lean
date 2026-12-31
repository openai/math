module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Claim
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Packet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Game
import OAI.Analysis.Langlands.Growth.Tropical

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

/-! # Scheduling N low/high intervals -/

section
open Real

namespace Schedule

/-! Negative log radii, translated. Low strip [x,x+a), high strip
[x-t-a,x-t+2a). x increases in steps of 10a. -/

def a (N : ℕ) := (100 * (N:ℝ))⁻¹

variable {N : ℕ}

/-- Start of low strip. -/
def x (i : Fin N) := i.val * (10 * a N)

/-- Start of high strip. -/
def y (t : ℝ) (i : Fin N) := x i - t - a N

def band (t : ℝ) (j i : Fin N) : Set ℝ :=
  Set.Icc (t + x j - x i - 3 * a N) (t + x j - x i + 3 * a N)

theorem width (hN : 0 < N) : 0 < a N ∧ a N ≤ 1/100 := by
  have : (1:ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · unfold a; positivity
  · rw [a, ← one_div]
    gcongr
    linarith

theorem seq (i : Fin N) : 0 ≤ x i ∧ x i ≤ 1/10 := by
  have := i.pos
  have h : (i.val:ℝ) < N := by exact_mod_cast i.isLt
  unfold x a
  constructor
  · positivity
  · field_simp
    linarith

theorem step {j i : Fin N} (h : j < i) : x j + 10 * a N ≤ x i := by
  unfold x
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by unfold a; positivity)

theorem carries (t : ℝ) (i : Fin N) {z q : ℝ}
    (hz : z ∈ Set.Ico (x i) (x i + a N))
    (hq : q ∈ Set.Icc t (t + a N)) :
    z - q ∈ Set.Ico (y t i) (y t i + 3 * a N) := by
  unfold y
  constructor <;> linarith [hz.1, hz.2, hq.1, hq.2]

theorem earlier (t : ℝ) {j i : Fin N} (h : j < i) :
    band t j i ⊆ Set.Icc (t - 1) t := by
  apply Set.Icc_subset_Icc
  · linarith [(seq i).2, (seq j).1, (width i.pos).2]
  · linarith [step h, (width i.pos).1]

theorem disjoint (t : ℝ) (i : Fin N) {j k : Fin N} (h : j ≠ k) :
    Disjoint (band t j i) (band t k i) := by
  wlog ht : j < k generalizing j k
  · exact (this h.symm ((lt_or_gt_of_ne h).resolve_left ht)).symm
  rw [Set.disjoint_left]
  intro z hz hw
  linarith [hz.2, hw.1, step ht, (width i.pos).1]

end Schedule

theorem weight_nn (p : Nat.Primes) : 0 ≤ weight p := by
  have h : (1:ℝ) ≤ p.val := by exact_mod_cast p.2.one_lt.le
  exact div_nonneg (log_nonneg h) (by positivity)

theorem mass_nn (s) : 0 ≤ mass s := Finset.sum_nonneg fun p _ => weight_nn p

namespace Trial
open Schedule
variable {N : ℕ} (d : Trial)

open Classical
def stripe (j i : Fin N) : Finset Nat.Primes :=
  d.failures.filter (fun p => log p.val ∈ band d.t j i)

theorem in_stripe {j i : Fin N} (h : j < i) {p : Nat.Primes}
    (hq : log p.val ∈ band d.t j i) (hf : ¬d.Small p) :
    p ∈ d.stripe j i :=
  Finset.mem_filter.mpr ⟨(d.mem_failures p).mpr ⟨earlier d.t h hq,hf⟩,hq⟩

theorem sum_stripe (s : Finset (Fin N)) (i : Fin N) :
    ∑ j ∈ s, mass (d.stripe j i) ≤ mass d.failures := by
  unfold mass
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => weight_nn p)
    exact Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  · intro j _ k _ h
    refine Finset.disjoint_left.mpr ?_
    exact fun p hp hp' => Set.disjoint_left.mp (disjoint d.t i h)
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp').2

end Trial

theorem trim (s : Finset Nat.Primes) {m e : ℝ} (he : 0 ≤ e)
    (hm : 0 ≤ m) (hs : m ≤ mass s) (h : ∀ p ∈ s, weight p ≤ e) :
    ∃ u ⊆ s, m ≤ mass u ∧ mass u ≤ m + e := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, hs, ?_⟩
    simpa [mass] using add_nonneg hm he
  | insert p s hp ih =>
    by_cases ht : m ≤ mass s
    · obtain ⟨u,hu,hu'⟩ := ih ht fun p hp => h p (Finset.mem_insert_of_mem hp)
      exact ⟨u,hu.trans (Finset.subset_insert _ _),hu'⟩
    · refine ⟨insert p s, Finset.Subset.refl _, hs, ?_⟩
      rw [mass, Finset.sum_insert hp, add_comm]
      exact add_le_add (not_le.mp ht).le (h p (Finset.mem_insert_self ..))

end

/-! # A single trial ready to sound the alarm -/

section
open Real

structure Alarm where
  S : Finset Nat.Primes
  B : ℝ
  C : ℝ
  d : Trial
  p : Scale
  valid : d.Valid S B
  rd : d.logRoot ≤ p.R
  tLarge : 4 ≤ d.t
  radius : 2^100 ≤ p.R
  sq : d.t ^ 2 ≤ p.R
  calibrate : p.R^65536 = exp d.t
  narrow : d.δ ≤ Schedule.a p.N
  gain : p.g = Code.gain d.Y d.m
  mPos : 0 < d.m
  cOne : 1 ≤ C
  lowLoss : Code.loss (4*C) * Code.rate d.m ≤ p.ε^2
  failures : mass d.failures ≤ p.ε^2 / 100
  spike : (p.M:ℝ)⁻¹ ≤ mass (d.spikes C)

/-- Sufficient threshold. -/
def Quiet : Prop := ∀ S, ∃ T, ∀ a : Alarm, a.S = S → a.d.t < T

namespace Alarm
variable (a : Alarm)

abbrev step := Schedule.a a.p.N
abbrev span := 3 * a.step
abbrev marks := Code.marks a.d.b a.d.χ a.d.m a.C

theorem step_pos : 0 < a.step := (Schedule.width a.p.count).1
theorem step_le : a.step ≤ 1/100 := (Schedule.width a.p.count).2

theorem exp_neg : exp (-a.d.t) = a.p.e 65536 := by rw [Real.exp_neg, ← a.calibrate]

theorem t_le : a.d.t ≤ a.p.R := le_trans (by nlinarith only [a.tLarge]) a.sq

theorem precision : exp (-(a.d.t ^ 2)) ≤ a.step := by
  calc
    _ ≤ exp (-a.d.t) := exp_le_exp.mpr (by nlinarith only [a.tLarge])
    _ ≤ _ := by
      rw [a.exp_neg]
      tropical unfold [Schedule.a] [a.p.large, a.p.num, a.p.n]

theorem spare (i : Fin a.p.N) : ∃ j, i ≠ j := by
  have : (2:ℝ) ≤ a.p.N := by tropical [a.p.inv, a.p.slack, a.p.n, a.p.unit]
  have hn : 1 < a.p.N := by exact_mod_cast this
  let : Nontrivial (Fin a.p.N) := ⟨⟨⟨0, a.p.count⟩, ⟨1, hn⟩, by simp⟩⟩
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, hj.symm⟩

structure Sample (u : Finset Nat.Primes) : Prop where
  spikes : u ⊆ a.d.spikes a.C
  trimmed : |a.span⁻¹ * mass u - (a.p.M:ℝ)⁻¹| ≤ a.p.e 7000

theorem span_pos : 0 < a.span := mul_pos (by norm_num) a.step_pos

theorem Sample.few {a : Alarm} {u} (h : a.Sample u) :
    a.span⁻¹ * mass u ≤ 2 / a.p.M := by
  have : a.p.e 7000 ≤ (a.p.M:ℝ)⁻¹ := by tropical [a.p.large, a.p.cap, a.p.m]
  rw [div_eq_mul_inv]
  linarith only [this, (abs_le.mp h.trimmed).2]

theorem sample : ∃ u, a.Sample u := by
  have thin (q) (hq : q ∈ a.d.spikes a.C) : weight q ≤ a.span * a.p.e 7000 := by
    have hw := ((a.d.mem_spikes _ _).mp hq).1

    have big := exp_le_exp.mpr hw.1
    rw [← a.calibrate, exp_log (by exact_mod_cast q.2.pos)] at big
    have log : Real.log q.val ≤ a.p.R+1 :=
      hw.2.trans (add_le_add a.t_le ((a.narrow.trans a.step_le).trans (by norm_num)))
    tropical unfold [Schedule.a, weight] [log, big, a.p.large, a.p.n, a.p.num]
  have mn : 0 ≤ (a.p.M:ℝ)⁻¹ := by positivity
  have sm : a.span * (a.p.M:ℝ)⁻¹ ≤ (a.p.M:ℝ)⁻¹ :=
    mul_le_of_le_one_left mn (by unfold span; linarith [a.step_le])
  obtain ⟨u, sub, l, r⟩ := trim _
    (mul_nonneg a.span_pos.le (a.p.pos_e _).le)
    (mul_nonneg a.span_pos.le mn)
    (sm.trans a.spike) thin
  refine ⟨u, sub, ?_⟩
  apply le_of_mul_le_mul_left _ a.span_pos
  rw [← abs_of_pos a.span_pos, ← abs_mul, abs_of_pos a.span_pos, mul_sub, mul_inv_cancel_left₀ a.span_pos.ne']
  exact (abs_of_nonneg (sub_nonneg.mpr l)).le.trans (sub_le_iff_le_add'.mpr r)

theorem impossible (clash : Clash) (P : Panel.Normal
    (Code.Ω a.d.Y a.d.m × Book.Pad (Code.Ω a.d.Y a.d.m)) (Code.rate a.d.m))
    (pack : Packet a.p a.marks P.X) : False := by
  apply clash _ _ (Code.play a.d.b a.d.χ a.d.m) _ P pack
  rw [a.gain]
  exact Code.ready _ _ a.mPos a.cOne a.lowLoss

end Alarm

end
