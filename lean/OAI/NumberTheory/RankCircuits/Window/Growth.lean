module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter Real
open scoped Topology


@[fun_prop] def PowGrowth (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∀ᶠ x in atTop, |f x| ≤ x^n

namespace PowGrowth

variable {f g : ℝ → ℝ}

@[fun_prop] lemma const (c : ℝ) : PowGrowth (fun _ => c) :=
  ⟨1, by simpa only [pow_one] using eventually_ge_atTop |c|⟩

@[fun_prop] lemma self : PowGrowth (fun x => x) := by
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_nonneg hx, pow_one]

lemma mono (hf : PowGrowth f) (h : ∀ᶠ x in atTop, |g x| ≤ |f x|) :
    PowGrowth g := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, (h.and hn).mono fun _ hp => hp.1.trans hp.2⟩

@[fun_prop] lemma add (hf : PowGrowth f) (hg : PowGrowth g) :
    PowGrowth (fun x => f x + g x) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨max m n + 1, ?_⟩
  filter_upwards [hm, hn, eventually_ge_atTop 2] with x hf hg hx
  have h1 : 1 ≤ x := by linarith
  have h0 := zero_le_one.trans h1
  calc
    _ ≤ x ^ m + x ^ n := (abs_add_le ..).trans (add_le_add hf hg)
    _ ≤ x ^ max m n + x ^ max m n := by
      gcongr <;> simp
    _ ≤ _ := by rw [pow_succ, ← mul_two]; gcongr

@[fun_prop] lemma mul (hf : PowGrowth f) (hg : PowGrowth g) :
    PowGrowth (fun x => f x * g x) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨m+n, ?_⟩
  filter_upwards [hm, hn] with x hf hg
  rw [abs_mul, pow_add]
  exact mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)

@[fun_prop] lemma pow (hf : PowGrowth f) (n : ℕ) :
    PowGrowth (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

@[fun_prop] lemma div_const (hf : PowGrowth f) (c : ℝ) :
    PowGrowth (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const _)

lemma decay_linear (hf : PowGrowth f) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => f x * exp (-b * x)) atTop (𝓝 0) := by
  obtain ⟨n, hn⟩ := hf
  refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n b hb)
  filter_upwards [hn] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), rpow_natCast]
  gcongr

lemma decay (hf : PowGrowth f) :
    Tendsto (fun x => f x * exp (-x)) atTop (𝓝 0) := by
  simpa using decay_linear hf zero_lt_one

end PowGrowth

end OAI.NumberTheory.RankCircuits.Window
