module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import OAI.NumberTheory.RankCircuits.Window.Echo.Approx
public import OAI.NumberTheory.RankCircuits.Window.Echo.Sparse

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Echo

open UnitAddTorus

private def triple (a b c : ℝ) : UnitAddTorus (Fin 3) :=
  ![(a : UnitAddCircle), (b : UnitAddCircle), (c : UnitAddCircle)]

private lemma criterion (k : Fin 3 → ℤ) (a b c : ℝ) :
    mFourier k (triple a b c) = 1 ↔ ∃ m : ℤ, k 0 * a + k 1 * b + k 2 * c = m := by
  simp [mFourier, triple, Fin.prod_univ_succ, ← Complex.exp_add,
    Complex.exp_eq_one_iff]
  refine exists_congr fun m => ?_
  let s := k 0 * a + k 1 * b + k 2 * c
  calc
    _ ↔ (s:ℂ) * (2 * π * Complex.I) = m * (2 * π * Complex.I) := by
      unfold s; push_cast; ring_nf
    _ ↔ (s:ℂ) = m := mul_left_inj' (by simp [pi_ne_zero])
    _ ↔ s = m := by exact_mod_cast Iff.rfl

variable {θ : Nat.Primes → ℝ}

private lemma resonance (k : Fin 3 → ℤ) {p : Nat.Primes} (hp : TraceAngle p (θ p)) :
    ∀ᶠ q in abundant, TraceAngle q (θ q) →
      mFourier k (triple (logp q / logp p) (logp q / logp p * (θ p / π)) (θ q / π)) = 1 →
      mFourier k (triple 0 (1/2) 0) = 1 := by
  simp_rw [criterion]
  by_cases hz : k 0 + k 1 * (θ p / π) = 0
  · obtain ⟨n, hn⟩ := hp.even_of_relation hz
    exact Eventually.of_forall fun _ _ _ => ⟨n, by rw [hn]; push_cast; ring⟩
  · filter_upwards [no_resonance θ (l := k 2)
      (div_ne_zero hz (logp_pos p).ne')] with q hq ht h
    obtain ⟨m, hm⟩ := h
    exact (hq ht m (by rw [← hm]; ring)).elim

private lemma round_lift {n : ℤ} {a b δ : ℝ}
    (h : dist (n • (a : UnitAddCircle)) (b : UnitAddCircle) < δ) :
    ∃ m : ℤ, |n * a - b - m| < δ := by
  rw [← AddCircle.coe_zsmul, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq,
    mul_one, zsmul_eq_mul] at h
  exact ⟨_, h⟩

private lemma cos_close {n j : ℤ} {a b δ : ℝ}
    (h : |n * (a / π) - b - j| < δ) :
    |cos (2 * n.natAbs * a) - cos (2 * π * b)| < 2 * π * δ := by
  have : cos (2 * n.natAbs * a) = cos (2 * n * a) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_cases (n:ℝ) with h|h <;> simp [h.1]
  rw [this, ← cos_add_int_mul_two_pi (2 * π * b) j]
  apply (abs_cos_sub_cos_le _ _).trans_lt
  convert! mul_lt_mul_of_pos_left h (show 0 < 2 * π by positivity) using 1
  nth_rw 3 [← abs_of_pos (show 0 < 2 * π by positivity)]
  rw [← abs_mul]
  congr 1
  field_simp; ring

private lemma gap_close {n m : ℤ} {p q : Nat.Primes} {δ : ℝ}
    (h : |n * (logp q / logp p) - 0 - m| < δ) :
    |2 * m.natAbs * logp p - 2 * n.natAbs * logp q| < 2 * logp p * δ := by
  have heq (a : ℤ) (b : Nat.Primes) : 2 * a.natAbs * logp b = |2 * a * logp b| := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_mul, abs_mul,
      abs_of_pos (logp_pos b), abs_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [heq, heq, abs_sub_comm]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans_lt
  have hp := logp_pos p
  have hz : 0 < 2 * logp p := by positivity
  convert! mul_lt_mul_of_pos_left h hz using 1
  rw [← abs_of_pos hz, ← abs_mul]
  congr 1
  field_simp; ring

theorem exists_pair {S : Set Nat.Primes} (hs : Sᶜ.Finite)
    (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      T < logp p ∧ T < logp q ∧
      |2 * m * logp p - 2 * n * logp q| < ε ∧
      |cos (2 * m * θ p) - (-1)| < ε ∧ |cos (2 * n * θ q) - 1| < ε := by
  have hlarge : ∀ᶠ p in abundant, p ∈ S ∧ T < logp p := by
    apply abundant_le_cofinite
    filter_upwards [hs, (finite_logp_le T).eventually_cofinite_notMem] with p hp hT
    exact ⟨hp, lt_of_not_ge (show ¬ logp p ≤ T from hT)⟩
  obtain ⟨p, hp, hp'⟩ := hlarge.exists
  obtain ⟨δ, hd, hd₁, hd₂⟩ : ∃ δ : ℝ, 0 < δ ∧
      2 * logp p * δ < min ε 1 ∧ 2 * π * (δ+δ) < min ε 1 := by
    have h₁ : ContinuousAt (fun δ => 2 * logp p * δ) 0 := by fun_prop
    have h₂ : ContinuousAt (fun δ => 2 * π * (δ + δ)) 0 := by fun_prop
    have this : ∀ᶠ δ : ℝ in 𝓝 0, 2 * logp p * δ < min ε 1 ∧ 2 * π * (δ+δ) < min ε 1 :=
      (h₁.eventually (gt_mem_nhds (by simp [he]))).and
        (h₂.eventually (gt_mem_nhds (by simp [he])))
    exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from eventually_mem_nhdsWithin).and
      (this.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨F, hF⟩ := approx_gen (d := Fin 3) hd
  obtain ⟨q, ⟨hq,hq'⟩, hr⟩ := (hlarge.and
    ((eventually_all_finset F).mpr (fun k _ => resonance k (ht p hp)))).exists
  let t := logp q / logp p
  obtain ⟨n, hn⟩ := hF (triple t (t * (θ p / π)) (θ q / π)) (triple 0 (1/2) 0)
    (fun k hk => hr k hk (ht q hq))
  have hn' (i : Fin 3) := (dist_le_pi_dist _ _ i).trans_lt hn
  obtain ⟨m, hm⟩ := round_lift (n := n) (a := t) (b := 0) (hn' 0)
  obtain ⟨j, hj⟩ := round_lift (n := n) (a := t * (θ p / π)) (b := 1/2) (hn' 1)
  obtain ⟨k, hk⟩ := round_lift (n := n) (a := θ q / π) (b := 0) (hn' 2)
  have hj' : |m * (θ p / π) - 1/2 - j| < δ + δ := by
    rw [show (m:ℝ) * (θ p / π) - 1/2 - j =
      (n * (t * (θ p / π)) - 1/2 - j) - (n*t-0-m) * (θ p / π) by ring]
    refine (abs_sub _ _).trans_lt (add_lt_add hj ?_)
    rw [abs_mul, abs_div, abs_of_nonneg (ht p hp).mem.1, abs_of_pos pi_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one pi_pos).mpr (ht p hp).mem.2)).trans_lt hm
  have hg := lt_min_iff.mp ((gap_close hm).trans hd₁)
  have hc := lt_min_iff.mp ((cos_close hj').trans hd₂)
  rw [show 2*π*(1/2) = π by ring, cos_pi] at hc
  have hc' := lt_min_iff.mp ((cos_close (hk.trans (lt_add_of_pos_right _ hd))).trans hd₂)
  rw [mul_zero, cos_zero] at hc'
  have hmpos : 0 < m.natAbs := by
    by_contra! h
    have := hc.2
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero, zero_mul, cos_zero] at this
    norm_num at this
  refine ⟨p, hp, q, hq, m.natAbs, n.natAbs, hmpos, ?_, hp', hq', hg.1, hc.1, hc'.1⟩
  by_contra! h
  have hlt := (abs_lt.mp hg.2).2
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero, zero_mul] at hlt
  have : (1:ℝ) ≤ m.natAbs := by exact_mod_cast hmpos
  nlinarith only [this, hlt, half_le_logp p]

end Echo

end OAI.NumberTheory.RankCircuits.Window
