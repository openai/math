module

public import OAI.NumberTheory.Langlands.LMS.DeterminationAPI
public import OAI.NumberTheory.Langlands.LMS.Normal
import OAI.NumberTheory.Langlands.LMS.Slope
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Determination by metric data

Given simultaneous families of points closed under basic operations,
we show metric data on its closure for lattice and grading is read
from metric data on the original family. Cf. P1 Q:determine.

By `Normal`, the closure consists of restrictions of projections of original points.
Thus ranks are readable by the metric slope (for projections)
and rank subtraction (for restrictions). Then gaps; then metric.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

open _root_.Filter Topology MeasureTheory
universe u v
variable {ι : Type*} {P : (ι → ℝ) → Prop}

namespace Readable

variable (hr : Readable P) {a b : ι → ℝ}
include hr

theorem op₁ (f : ℝ → ℝ) (hf : Continuous f) (ha : P a) : P (fun i => f (a i)) :=
  hr.op (fun p => f p.1) (hf.comp continuous_fst) ha ha

theorem add (ha : P a) (hb : P b) : P (fun i => a i + b i) :=
  hr.op (fun p => p.1 + p.2) (by fun_prop) ha hb

theorem sub (ha : P a) (hb : P b) : P (fun i => a i - b i) :=
  hr.op (fun p => p.1 - p.2) (by fun_prop) ha hb

theorem mul (ha : P a) (hb : P b) : P (fun i => a i * b i) :=
  hr.op (fun p => p.1 * p.2) (by fun_prop) ha hb

theorem const_mul (c : ℝ) (ha : P a) : P (fun i => c * a i) :=
  hr.mul (hr.const c) ha

theorem div_const (ha : P a) (c : ℝ) : P (fun i => a i / c) := by
  simpa only [div_eq_mul_inv] using hr.mul ha (hr.const c⁻¹)

theorem of_const_mul (c : ℝ) (hc : c ≠ 0) (ha : P (fun i => c * a i)) : P a := by
  simpa [hc] using hr.const_mul c⁻¹ ha

theorem sum {α : Type*} (s : Finset α) (f : α → ι → ℝ) (hf : ∀ k ∈ s, P (f k)) :
    P (fun i => ∑ k ∈ s, f k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr.const 0
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact hr.add (hf k (Finset.mem_insert_self ..))
      (ih fun k h => hf k (Finset.mem_insert_of_mem h))

end Readable

private theorem riemann_bounds (f : ℝ → ℝ) (h : Antitone f) (h₀ : ∀ t, 0 ≤ f t)
    (n : ℕ) (hn : (0 : ℝ) < n) :
    let s := (∑ k ∈ Finset.range (n*n), f (k / n)) / n
    let i := ∫ t in 0..(n : ℝ), f t
    i ≤ s ∧ s ≤ i + f 0 / n := by
  dsimp only
  have a : AntitoneOn (fun t => f (t / n)) (Set.Icc 0 (0 + ((n*n : ℕ) : ℝ))) :=
    fun _ _ _ _ hle => h (div_le_div_of_nonneg_right hle hn.le)
  have hlo := a.integral_le_sum
  have hhi := a.sum_le_integral
  simp only [zero_add, intervalIntegral.integral_comp_div f hn.ne',
    zero_div, Nat.cast_mul, mul_div_cancel_right₀ _ hn.ne', smul_eq_mul] at hlo hhi
  refine ⟨(le_div_iff₀' hn).mpr hlo, ?_⟩
  rw [div_le_iff₀' hn, mul_add, mul_div_cancel₀ _ hn.ne']
  have he := Finset.sum_range_succ' (fun k => f (k / n)) (n*n)
  rw [Finset.sum_range_succ, Nat.cast_zero, zero_div] at he
  exact (le_add_of_nonneg_right (h₀ _)).trans (he.le.trans (add_le_add_left hhi _))

theorem tendsto_riemann (f : ℝ → ℝ) (h : Antitone f) (h₀ : ∀ t, 0 ≤ f t)
    (hi : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n*n), f (k / n)) / n)
      atTop (𝓝 (∫ t in Set.Ioi 0, f t)) := by
  have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := intervalIntegral_tendsto_integral_Ioi _ hi hc
  have hu := hl.add ((tendsto_const_nhds (x := f 0)).div_atTop hc)
  rw [add_zero] at hu
  have ev := hc.eventually (eventually_gt_atTop 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (ev.mono fun n hn => (riemann_bounds f h h₀ n hn).1)
    (ev.mono fun n hn => (riemann_bounds f h h₀ n hn).2)

theorem Readable.integral (hr : Readable P)
    (f : ι → ℝ → ℝ) (h : ∀ i, Antitone (f i)) (h₀ : ∀ i t, 0 ≤ f i t)
    (hi : ∀ i, IntegrableOn (f i) (Set.Ioi 0)) (hf : ∀ t, P (fun i => f i t)) :
    P (fun i => ∫ t in Set.Ioi 0, f i t) :=
  hr.lim (fun n => hr.div_const (hr.sum (Finset.range (n*n))
    (fun k i => f i (k / n)) (fun _ _ => hf _)) n)
    (fun i => tendsto_riemann _ (h i) (h₀ i) (hi i))

variable {C : Ac} [Tensor C] [Rows C] {S : ι → LMS C} {F : Family S}

/-- Readability of ranks. -/
def ReadRank (P : (ι → ℝ) → Prop) (F : Family S) : Prop :=
  ∀ ⦃A⦄ ⦃x : ∀ i, S i A⦄, F.has x → P (fun i => rk (x i))

theorem ReadRank.dist (h : ReadRank P F) (hr : Readable P)
    (hs : ∀ ⦃A⦄ ⦃x y : ∀ i, S i A⦄, F.has x → F.has y → F.has (x ⊔ y)) :
    ReadDist P F := by
  intro A x y hx hy
  have g {z w : ∀ i, S i A} (hz : F.has z) (hw : F.has w) :
      P (fun i => gap (z i) (w i)) := by
    simp only [gap_eq]
    exact hr.sub (h (hs hz hw)) (h hw)
  have s {z w : ∀ i, S i A} (hz : F.has z) (hw : F.has w) :
      P (fun i => sqGap (z i) (w i)) :=
    hr.const_mul 2 (hr.integral (fun i t => gap (z i) (shift (w i) t))
      (fun _ _ _ hle => gap_anti_right (shift_mono le_rfl hle) _)
      (fun _ _ => gap_nonneg ..) (fun _ => integrableOn_gap_shift ..)
      (fun _ => g hz (F.shift hw _)))
  simpa [← BTMetric.dist_sq] using
    hr.op₁ Real.sqrt Real.continuous_sqrt (hr.add (s hx hy) (s hy hx))

theorem ReadDist.project_rank (hd : ReadDist P F) (hr : Readable P) :
    ReadRank P F.project := by
  rintro A _ ⟨B, h, z, hz, rfl⟩
  let c := A.dim / h.sum.dim
  apply hr.of_const_mul c (div_ne_zero A.dim_ne_zero h.sum.dim_ne_zero)
  refine hr.lim (x := fun n i =>
    (dist (z i) ((S i).probe h n) ^ 2 - (n : ℝ)^2 * c) / (2 * n)) ?_
      (fun i => ((S i).tendsto_probe_slope h (z i)).comp tendsto_natCast_atTop_atTop)
  exact fun n => hr.div_const (hr.sub
    (hr.op₁ (· ^ 2) (by fun_prop)
      (hd hz (F.sum (F.shift (F.zero A) (-(n:ℝ))) (F.zero B) h)))
    (hr.const _)) _

theorem ReadDist.hull_rank (hd : ReadDist P F) (hr : Readable P) :
    ReadRank P F.hull := by
  rintro B _ ⟨A, h, z, hz, rfl⟩
  have h₁ := hd.project_rank hr hz
  have h₂ := hd.project_rank hr (Family.HasProj.proj h hz)
  apply hr.of_const_mul B.dim B.dim_ne_zero
  convert hr.sub (hr.const_mul h.sum.dim h₁) (hr.const_mul A.dim h₂) using 1
  ext i
  exact eq_sub_of_add_eq' ((S i).rk_grading h (z i))

theorem ReadDist.hull_dist (hd : ReadDist P F) (hr : Readable P) :
    ReadDist P F.hull :=
  (hd.hull_rank hr).dist hr (fun _ _ _ => F.hull_full.sup)

theorem familyTheory : FamilyTheory.{u,v} where
  extend F _ hr hd :=
    ⟨F.hull, F.le_hull, F.hull_full, hd.hull_dist hr, hd.hull_rank hr⟩

end OAI.NumberTheory.Langlands.LMS
