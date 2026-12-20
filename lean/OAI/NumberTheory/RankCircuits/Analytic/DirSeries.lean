module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.NumberTheory.RankCircuits.Analytic.PNT
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
public import OAI.NumberTheory.RankCircuits.Cash

/-! Series over prime powers in the half-plane of absolute convergence. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DirSeries


open PNT Set Filter
open scoped Topology

abbrev PP := Nat.Primes × ℕ+

namespace PP

variable (q : PP)

abbrev p := q.1
abbrev k := q.2.val
lemma k_pos : 0 < q.k := q.2.property

def y : ℝ := q.k * logp q.p

lemma y_pos : 0 < q.y :=
  mul_pos (by exact_mod_cast q.k_pos) (logp_pos q.p)

end PP

/-- Absolute convergence parameter (real). -/
def Abs (c : PP → ℂ) (σ : ℝ) : Prop :=
  Summable fun q ↦ ‖c q‖ * Real.exp (-σ * q.y)

variable {c : PP → ℂ} {σ τ : ℝ}

lemma summable_prime (h : 1 < σ) :
    Summable fun p : Nat.Primes ↦ Real.exp (-σ * logp p) := by
  refine ((Real.summable_one_div_nat_rpow.mpr h).comp_injective
    (Subtype.val_injective (p := Nat.Prime))).congr fun p ↦ ?_
  dsimp
  rw [one_div, Real.rpow_def_of_pos (by exact_mod_cast p.property.pos), ← Real.exp_neg]
  congr 1
  cash unfold [logp]

lemma summable_geo {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun n : ℕ+ ↦ Real.exp (-a * (n.val - b)) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  refine ((h.mul_right (Real.exp (a*b))).comp_injective
    (show Function.Injective (fun n : ℕ+ ↦ n.val) from Subtype.val_injective)).congr fun n ↦ ?_
  dsimp
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  cash

lemma abs_of_power_bound (b : ℝ) (hs : 0 < σ) (hb : 1 < σ * b) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ q, c q ≠ 0 → b ≤ q.k ∧ ‖c q‖ ≤ C) : Abs c σ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (((summable_prime hb).mul_of_nonneg
    (summable_geo (mul_pos hs hl) b)
    (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)).mul_left C).of_nonneg_of_le
      (fun q ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) fun q ↦ ?_
  rw [← Real.exp_add]
  by_cases h : c q = 0
  · rw [h, norm_zero, zero_mul]
    positivity
  obtain ⟨hk,hc'⟩ := hc q h
  refine mul_le_mul hc' (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC
  have hlp : Real.log 2 ≤ logp q.p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast q.p.property.two_le)
  cash [q.k - b] unfold [PP.y]

lemma abs_of_bound (h : 1 < σ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ q, ‖c q‖ ≤ C) : Abs c σ :=
  abs_of_power_bound 1 (lt_trans zero_lt_one h) (by rwa [mul_one]) C hC
    (fun q _ ↦ ⟨by exact_mod_cast q.k_pos, hc q⟩)

lemma summable_pp (h : 1 < σ) :
    Summable (fun q : PP ↦ Real.exp (-σ * q.y)) := by
  simpa only [Abs, norm_one, one_mul] using
    abs_of_bound (c := fun _ ↦ 1) h 1 zero_le_one (by simp)

lemma finite_y_le (x : ℝ) : {q : PP | q.y ≤ x}.Finite := by
  have hf := (summable_pp (σ := 2) (by norm_num)).tendsto_cofinite_zero
  refine (mem_cofinite.mp (hf.eventually (gt_mem_nhds (Real.exp_pos (-2*x))))).subset ?_
  intro q (hq : q.y ≤ x)
  change ¬ Real.exp (-2 * q.y) < _
  rw [Real.exp_lt_exp]
  cash

def through (x : ℝ) : Finset PP := (finite_y_le x).toFinset

@[simp] lemma mem_through {x : ℝ} {q : PP} : q ∈ through x ↔ q.y ≤ x :=
  Set.Finite.mem_toFinset _

lemma Abs.mono (h : Abs c σ) (hle : σ ≤ τ) : Abs c τ :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun q ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by cash [q.y_pos])) (norm_nonneg _))
    h

def diff (c : PP → ℂ) (q : PP) : ℂ := c q * q.y

lemma Abs.diff (h : Abs c σ) (hlt : σ < τ) : Abs (diff c) τ := by
  refine (Summable.mul_left (τ-σ)⁻¹ h).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun q ↦ ?_)
  rw [DirSeries.diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg q.y_pos.le]
  have he := Real.exp_add ((τ-σ) * q.y) (-τ * q.y)
  rw [show (τ-σ)*q.y + -τ*q.y = -σ*q.y by cash] at he
  rw [he]
  rw [le_inv_mul_iff₀ (sub_pos.mpr hlt)]
  cash [Real.add_one_le_exp ((τ-σ)*q.y), Real.exp_pos (-τ*q.y), ‖c q‖ * Real.exp (-τ*q.y), norm_nonneg (c q)]

def term (c : PP → ℂ) (s : ℂ) (q : PP) := c q * Complex.exp (-s * q.y)

def total (c : PP → ℂ) (s : ℂ) := ∑' q, term c s q

variable {s : ℂ}

lemma norm_term (q : PP) : ‖term c s q‖ = ‖c q‖ * Real.exp (-s.re * q.y) := by
  simp [term, Complex.norm_exp]

lemma Abs.sum (h : Abs c s.re) : Summable (term c s) :=
  .of_norm (by simp_rw [norm_term]; exact h)

lemma Abs.hasSum (h : Abs c s.re) : HasSum (term c s) (total c s) :=
  h.sum.hasSum

lemma half_open (x : ℝ) : IsOpen {s : ℂ | x < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

lemma half_conn (x : ℝ) : IsPreconnected {s : ℂ | x < s.re} :=
  (convex_halfSpace_gt Complex.reLm.isLinear x).isPreconnected

lemma Abs.hasDerivAt (h : Abs c σ) (hs : σ < s.re) :
    HasDerivAt (total c) (-total (DirSeries.diff c) s) s := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [total, ← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun q s ↦ term c s q)
    (g' := fun q s ↦ -term (DirSeries.diff c) s q)
    (h.diff hτ) (half_open τ) (half_conn τ) ?_ ?_ hτ' (h.mono hs.le).sum hτ'
  · intro q z _
    unfold term DirSeries.diff
    refine (((hasDerivAt_id' z).neg.mul_const (q.y : ℂ)).cexp.const_mul (c q)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  · intro q z (hz : τ < z.re)
    rw [norm_neg, norm_term]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by cash [q.y_pos])) (norm_nonneg _)

end OAI.NumberTheory.RankCircuits.DirSeries
