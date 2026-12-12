module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Set Real
open scoped NNReal

structure PairedAnnuli where
  S : ℝ
  c : ℝ
  c' : ℝ
  left_lt : exp (-S) < c
  lt_right : c < c'
  right_le : c' ≤ 1
  e : ℕ+
  root : ℂ
  norm_root_pow : ‖root‖ ^ (e : ℕ) = c

namespace PairedAnnuli

variable (b : PairedAnnuli)

lemma c_pos : 0 < b.c := (exp_pos _).trans b.left_lt

lemma c'_pos : 0 < b.c' := b.c_pos.trans b.lt_right

lemma left_lt_right : exp (-b.S) < b.c' := b.left_lt.trans b.lt_right

lemma e_pos : 0 < (b.e : ℕ) := b.e.pos

lemma S_pos : 0 < b.S := neg_neg_iff_pos.mp (exp_lt_one_iff.mp (b.left_lt_right.trans_le b.right_le))

lemma log_margin_pos : 0 < b.S + log b.c' := by
  have := (lt_log_iff_exp_lt b.c'_pos).mpr b.left_lt_right
  linarith

/-- Open annulus on the cover. -/
def domain : Set ℂ :=
  {z | ‖z‖ ^ (b.e : ℕ) ∈ Ioo (exp (-b.S)) b.c'}

/-- Closed annulus on the cover. -/
def shell : Set ℂ :=
  {z | ‖z‖ ^ (b.e : ℕ) ∈ Icc (exp (-b.S)) b.c'}

lemma root_mem : b.root ∈ b.domain := by
  rw [domain, mem_ofPred, b.norm_root_pow]
  exact ⟨b.left_lt, b.lt_right⟩

lemma domain_subset_shell : b.domain ⊆ b.shell :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

variable {z : ℂ}

lemma norm_pow_pos (hz : z ∈ b.shell) : 0 < ‖z‖ ^ (b.e : ℕ) :=
  (exp_pos _).trans_le hz.1

lemma ne_zero (hz : z ∈ b.shell) : z ≠ 0 := by
  rintro rfl
  simpa [b.e_pos.ne'] using b.norm_pow_pos hz

lemma isOpen_domain : IsOpen b.domain :=
  isOpen_Ioo.preimage (continuous_norm.pow _)

lemma isClosed_shell : IsClosed b.shell :=
  isClosed_Icc.preimage (continuous_norm.pow _)

lemma closure_domain_subset_shell : closure b.domain ⊆ b.shell :=
  closure_minimal b.domain_subset_shell b.isClosed_shell

/-- Fraction on the base, evaluated at the projected coordinate.
Equals 1 on the inner circle. -/
def depth (z : ℂ) : ℝ :=
  (log b.c' - log (‖z‖ ^ (b.e : ℕ))) / (b.S + log b.c')

lemma depth_pos (hz : z ∈ b.domain) : 0 < b.depth z :=
  div_pos (sub_pos.mpr (log_lt_log ((exp_pos _).trans hz.1) hz.2)) b.log_margin_pos

lemma depth_lt (hz : z ∈ b.domain) : b.depth z < 1 := by
  apply (div_lt_one b.log_margin_pos).mpr
  have := log_lt_log (exp_pos _) hz.1
  rw [log_exp] at this
  linarith

def h : ℝ :=
  (log b.c' - log b.c) / (b.S + log b.c')

lemma depth_root : b.depth b.root = b.h := by rw [depth, b.norm_root_pow, h]

lemma h_pos : 0 < b.h := b.depth_root ▸ b.depth_pos b.root_mem

lemma h_lt : b.h < 1 := b.depth_root ▸ b.depth_lt b.root_mem

def low : ℝ := exp (-b.S / b.e)
def high : ℝ := exp (log b.c' / b.e)

lemma low_pos : 0 < b.low := exp_pos _

lemma high_pos : 0 < b.high := exp_pos _

lemma low_pow : b.low ^ (b.e : ℕ) = exp (-b.S) := by
  rw [low, ← exp_nat_mul, mul_div_cancel₀ _]
  exact_mod_cast b.e_pos.ne'

lemma high_pow : b.high ^ (b.e : ℕ) = b.c' := by
  rw [high, ← exp_nat_mul, mul_div_cancel₀ _, exp_log b.c'_pos]
  exact_mod_cast b.e_pos.ne'

lemma low_lt_high : b.low < b.high := by
  rw [← pow_lt_pow_iff_left₀ b.low_pos.le b.high_pos.le b.e_pos.ne', b.low_pow, b.high_pow]
  exact b.left_lt_right

lemma mem_domain : z ∈ b.domain ↔ ‖z‖ ∈ Ioo b.low b.high := by
  rw [domain, mem_ofPred, mem_Ioo, mem_Ioo, ← low_pow, ← high_pow,
    pow_lt_pow_iff_left₀ b.low_pos.le (norm_nonneg _) b.e_pos.ne',
    pow_lt_pow_iff_left₀ (norm_nonneg _) b.high_pos.le b.e_pos.ne']

lemma mem_shell : z ∈ b.shell ↔ ‖z‖ ∈ Icc b.low b.high := by
  rw [shell, mem_ofPred, mem_Icc, mem_Icc, ← low_pow, ← high_pow,
    pow_le_pow_iff_left₀ b.low_pos.le (norm_nonneg _) b.e_pos.ne',
    pow_le_pow_iff_left₀ (norm_nonneg _) b.high_pos.le b.e_pos.ne']

lemma frontier_domain (hz : z ∈ frontier b.domain) : ‖z‖ = b.low ∨ ‖z‖ = b.high := by
  rw [b.isOpen_domain.frontier_eq] at hz
  obtain ⟨hl, hr⟩ := b.mem_shell.mp (b.closure_domain_subset_shell hz.1)
  exact or_iff_not_imp_left.mpr fun h => hr.eq_or_lt.resolve_right fun h' =>
    hz.2 <| b.mem_domain.mpr ⟨hl.lt_of_ne (Ne.symm h), h'⟩

lemma shell_subset : b.shell ⊆ Metric.closedBall 0 b.high :=
  fun _ hz => mem_closedBall_zero_iff.mpr (b.mem_shell.mp hz).2

lemma compact_shell : IsCompact b.shell :=
  (isCompact_closedBall _ _).of_isClosed_subset b.isClosed_shell b.shell_subset

/-- Parametrization of the inner circle. -/
def phase (θ : Circle) : ℂ := b.low * (θ : ℂ)

lemma continuous_phase : Continuous b.phase :=
  continuous_const.mul continuous_subtype_val

lemma norm_phase (θ : Circle) : ‖b.phase θ‖ = b.low := by
  simp [phase, abs_of_pos b.low_pos]

lemma phase_mem (θ : Circle) : b.phase θ ∈ b.shell :=
  b.mem_shell.mpr (by rw [norm_phase]; exact ⟨le_rfl, b.low_lt_high.le⟩)

lemma phase_arg (hz : ‖z‖ = b.low) : b.phase (Circle.exp z.arg) = z := by
  rw [phase, ← hz, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

lemma depth_low (hz : ‖z‖ = b.low) : b.depth z = 1 := by
  rw [depth, hz, b.low_pow, log_exp, sub_neg_eq_add, add_comm, div_self b.log_margin_pos.ne']

lemma depth_high (hz : ‖z‖ = b.high) : b.depth z = 0 := by
  rw [depth, hz, b.high_pow, sub_self, zero_div]

lemma depth_phase (θ : Circle) : b.depth (b.phase θ) = 1 :=
  b.depth_low (b.norm_phase θ)

/-- The base as a annulusPair of covering degree 1. -/
def base : PairedAnnuli :=
  { b with
    e := 1
    root := b.root ^ (b.e : ℕ)
    norm_root_pow := by simp [b.norm_root_pow] }

lemma low_base : b.base.low = exp (-b.S) :=
  (pow_one _).symm.trans b.base.low_pow

lemma high_base : b.base.high = b.c' :=
  (pow_one _).symm.trans b.base.high_pow

lemma pow_mem_domain :
    z ^ (b.e : ℕ) ∈ b.base.domain ↔ z ∈ b.domain := by
  rw [b.base.mem_domain, norm_pow, b.low_base, b.high_base]
  rfl

lemma pow_mem_shell :
    z ^ (b.e : ℕ) ∈ b.base.shell ↔ z ∈ b.shell := by
  rw [b.base.mem_shell, norm_pow, b.low_base, b.high_base]
  rfl

lemma pow_frontier (hz : z ∈ frontier b.domain) :
    z ^ (b.e : ℕ) ∈ frontier b.base.domain := by
  have h : MapsTo (fun z : ℂ => z ^ (b.e : ℕ)) b.domain b.base.domain :=
    fun _ => b.pow_mem_domain.mpr
  rw [b.base.isOpen_domain.frontier_eq]
  rw [b.isOpen_domain.frontier_eq] at hz
  exact ⟨h.closure (continuous_id.pow _) hz.1, fun hh => hz.2 (b.pow_mem_domain.mp hh)⟩

lemma phase_pow (θ : Circle) :
    b.phase θ ^ (b.e : ℕ) = b.base.phase (θ ^ (b.e : ℕ)) := by
  rw [phase, phase, mul_pow, ← Complex.ofReal_pow, b.low_pow, low_base]
  simp

end PairedAnnuli

/-- Step count for comparing along radius `c`, going either way by at most
half a revolution. -/
def chainCount (c c' S₀ : ℝ) : ℕ :=
  ⌈4 * π * c / min (c - exp (-S₀)) (c' - c)⌉₊ + 1

/-- Harnack factor. -/
def factor (c c' S₀ : ℝ) : ℝ≥0 :=
  4 ^ chainCount c c' S₀

lemma one_le_factor (c c' S₀ : ℝ) : 1 ≤ factor c c' S₀ :=
  one_le_pow₀ (by norm_num)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
