module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Oscillation
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Pressure
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Stationary selection from energy -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk
open Filter Finset

lemma eventually_poly_le (C : ℝ) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, C * (p+1 : ℝ)^d ≤ δ * 2^p := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt d
    (show (1:ℝ)<2 from one_lt_two)).comp (tendsto_add_atTop_nat 1)).const_mul (C*2)
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds hδ)] with p hp
  rw [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ, ← mul_div_assoc,
    div_le_iff₀ (by positivity)] at hp
  linarith only [hp]

namespace Selection
open Classical

private def mass (v : Node → ℝ) (w : Node) := ((w.depth:ℝ)+1) * v w ^ 2

private def total (N : ℕ) (v : Node → ℝ) := ∑ r ∈ range N, ave r v

variable {N : ℕ} {x y : Node → ℝ}

private lemma total_mass : total N (mass x) = energy N x := by
  refine sum_congr rfl fun r _ => ?_
  rw [← ave_mul]
  exact ave_congr _ fun w hw => by simp [mass, hw]

private lemma total_mono (h : ∀ w, w.depth < N → x w ≤ y w) : total N x ≤ total N y :=
  sum_le_sum fun _ hr => ave_mono _ fun w hw => h w (hw ▸ mem_range.mp hr)

private lemma total_add : total N (fun w => x w + y w) = total N x + total N y := by
  simp only [total, ave_add, sum_add_distrib]

private lemma total_mul (c : ℝ) : total N (fun w => c * x w) = c * total N x := by
  simp only [total, ave_mul, mul_sum]

private lemma total_depth (f : ℕ → ℝ) :
    total N (fun w => f w.depth) = ∑ r ∈ range N, f r :=
  sum_congr rfl fun r _ => (ave_congr r fun _ hw => congrArg f hw).trans (ave_const ..)

variable (m : ℕ) (v : ℕ → Node → ℝ)

private def size (m : ℕ) : ℝ := 2 * ((m:ℝ)+2) * (m:ℝ)^4 + 1
private def beta (m : ℕ) : ℝ := 1 / (2 * size m)

private lemma size_ge : 1 ≤ size m := le_add_of_nonneg_left (by positivity)
private lemma beta_pos : 0 < beta m := by unfold beta size; positivity

private def Full (s : Set (ℕ × Node)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in atTop, ∃ z : Node → ℝ,
    total (2 ^ spanN m p) z ≤ δ * 2^p ∧
    ∀ w : Node, w.depth < 2 ^ spanN m p → 0 ≤ z w ∧
      (beta m ≤ ((w.depth:ℝ)+1) * v p w → (p,w) ∉ s → mass (v p) w ≤ z w)

private lemma full {s : Set (ℕ × Node)}
    (h : ∀ᶠ p : ℕ in atTop, ∀ w : Node, w.depth < 2 ^ spanN m p →
        beta m ≤ ((w.depth:ℝ)+1) * v p w → (p,w) ∈ s) :
    Full m v s := by
  intro δ hδ
  filter_upwards [h] with p hp
  refine ⟨fun _ => 0, ?_, fun w hw => ⟨le_rfl, fun b e => (e (hp w hw b)).elim⟩⟩
  simp only [total, ave_const, sum_const_zero]
  positivity

-- Full energy measure among samples above the scaled velocity threshold.
private def typical : Filter (ℕ × Node) where
  sets := {s | Full m v s}
  univ_sets := full m v (Eventually.of_forall fun _ _ _ _ => trivial)
  sets_of_superset := by
    intro _ _ h sub δ hδ
    filter_upwards [h δ hδ] with p hp
    obtain ⟨z,tz,bz⟩ := hp
    exact ⟨z,tz,fun w hw => ⟨(bz w hw).1, fun b e => (bz w hw).2 b (mt (@sub _) e)⟩⟩
  inter_sets := by
    intro s t hs ht δ hδ
    filter_upwards [hs _ (half_pos hδ), ht _ (half_pos hδ)] with p hp hq
    obtain ⟨z,tz,bz⟩ := hp
    obtain ⟨u,tu,bu⟩ := hq
    refine ⟨fun w => z w + u w, by rw [total_add]; linarith, fun w hw => ?_⟩
    obtain ⟨nz,hz⟩ := bz w hw
    obtain ⟨nu,hu⟩ := bu w hw
    refine ⟨add_nonneg nz nu, fun b e => ?_⟩
    by_cases a : (p,w) ∈ s
    · exact (hu b fun k => e ⟨a,k⟩).trans (le_add_of_nonneg_left nz)
    exact (hz b a).trans (le_add_of_nonneg_right nu)

private lemma tail (p : ℕ) :
    total (2 ^ spanN m p) (fun w => (beta m)^2 * (1 / ((w.depth:ℝ)+1))) ≤
      (1/2:ℝ) * 2^p := by
  have hb : (beta m)^2 * size m ≤ 1/2 := by
    have hs := size_ge m
    have : 0 < size m := by linarith
    unfold beta
    field_simp
    linarith
  rw [total_mul, total_depth (fun r => 1 / ((r:ℝ)+1))]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [mul_assoc _ (size m)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans (harmonic_sum_bound _)
  unfold size spanN
  push_cast
  linarith [show (1:ℝ) ≤ 2^p from one_le_pow₀ (by norm_num)]

private lemma mass_le {w : Node} {B : ℝ} (hx : 0 ≤ x w)
    (h : ((w.depth:ℝ)+1) * x w ≤ B) :
    mass x w ≤ B^2 * (1 / ((w.depth:ℝ)+1)) := by
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h 2)
  exact le_of_eq (by unfold mass; ring)

variable {m v} {C : ℝ} {d : ℕ} (hv : ∀ᶠ p : ℕ in atTop, ∀ w : Node,
  w.depth < 2 ^ spanN m p → 0 ≤ v p w ∧ ((w.depth:ℝ)+1) * v p w ≤ C * (p+1:ℝ)^d)
include hv

private lemma proper (he : ∀ᶠ p : ℕ in atTop, (2:ℝ)^p ≤ energy (2 ^ spanN m p) (v p)) :
    (typical m v).NeBot := by
  constructor
  intro e
  have emp : (∅ : Set (ℕ × Node)) ∈ typical m v := by rw [e]; simp
  change Full m v ∅ at emp
  obtain ⟨p,en,b,z,tz,bz⟩ := (he.and (hv.and (emp (1/4) (by norm_num)))).exists
  have tz' := add_le_add tz (tail m p)
  rw [← total_add] at tz'
  have imp : (2:ℝ)^p ≤ 1/4 * 2^p + 1/2 * 2^p := by
    rw [← total_mass] at en
    refine en.trans (le_trans (total_mono fun w hw => ?_) tz')
    obtain ⟨nn,core⟩ := bz w hw
    rcases le_total (beta m) (((w.depth:ℝ)+1) * v p w) with h | h
    · exact (core h (by simp)).trans (le_add_of_nonneg_right (by positivity))
    exact (mass_le (b w hw).1 h).trans (le_add_of_nonneg_left nn)
  linarith [show (0:ℝ)<2^p by positivity]

omit hv in
private lemma shallow_cost (k : ℕ) :
    total N (fun w => if w.depth < k then 1 else 0) ≤ k := by
  rw [total_depth (fun r => if r<k then 1 else 0), ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have sub : (range N).filter (fun r => r < k) ⊆ range k :=
    fun _ hr => mem_range.mpr (mem_filter.mp hr).2
  exact_mod_cast (card_le_card sub).trans (card_range k).le

private lemma deep (k : ℕ) : Full m v {x | k ≤ x.2.depth} := by
  intro δ hδ
  filter_upwards [hv, eventually_poly_le (C^2*k) (d*2) hδ] with p b small
  let B := C * (p+1:ℝ)^d
  refine ⟨fun w => B^2 * (if w.depth < k then 1 else 0), ?_, fun w hw => ⟨?_,fun _ bad => ?_⟩⟩
  · rw [total_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (shallow_cost k) (sq_nonneg _))
    exact le_trans (le_of_eq (by unfold B; ring)) small
  · exact mul_nonneg (sq_nonneg _) (by split <;> norm_num)
  · dsimp only
    rw [ite_eq_left (lt_of_not_ge bad)]
    refine le_trans (mass_le (b w hw).1 (b w hw).2)
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [div_le_one (by positivity)]
    simp

private lemma flat (g : ℕ → Node → ℕ → ℝ) (A : ℝ) (a : ℕ)
    (hg : ∀ᶠ p in atTop, Test (2 ^ spanN m p) (g p) (A * (p+1 : ℝ)^a))
    (ε : ℝ) (hε : 0 < ε) :
    Full m v {x | ∀ i ≤ x.2.depth, ∀ j ≤ x.2.depth, |g x.1 x.2 i - g x.1 x.2 j| ≤ ε} := by
  intro δ hδ
  let r := 8 / ε^2
  have nr : 0 ≤ r := by unfold r; positivity
  have sm := eventually_poly_le (r*C^2*(2*A)^2) (d*2+a*2) hδ
  filter_upwards [hv,hg,sm] with p b test small
  let B := C * (p+1:ℝ)^d
  let K := A * (p+1:ℝ)^a
  let Z := Test.gain (g p) K
  refine ⟨fun w => B^2 * r * Z w, ?_, fun w hw => ⟨?_,fun _ bad => ?_⟩⟩
  · rw [total_mul]
    apply le_trans (mul_le_mul_of_nonneg_left test.total (show 0 ≤ B^2*r by positivity))
    exact le_trans (le_of_eq (by unfold B; ring)) small
  · exact mul_nonneg (by positivity) (test.gain_nonneg hw)
  · dsimp only
    push Not at bad
    obtain ⟨i,hi,j,hj,e⟩ := bad
    have cost : ε^2 ≤ 8 * ((w.depth:ℝ)+1) * Z w :=
      (sq_le_sq.mpr ((abs_of_pos hε).le.trans e.le)).trans (test.oscillation hw hi hj)
    rw [mul_assoc]
    refine le_trans (mass_le (b w hw).1 (b w hw).2) (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    unfold r
    field_simp
    linarith only [cost]

end Selection

open Selection in
theorem selectStationary : Select := by
  intro m v C d he hv
  have := proper hv he
  let U := Ultrafilter.of (typical m v)
  have lift {P : ℕ × Node → Prop} (h : Full m v {x | P x}) :
      ∀ᶠ x in (U : Filter (ℕ × Node)), P x := Ultrafilter.of_le (typical m v) h
  refine ⟨U, ?_, ?_, ?_, ?_, fun g A a hg ε hε => lift (flat hv g A a hg ε hε)⟩
  · exact tendsto_atTop.2 fun k => lift (full m v ((eventually_ge_atTop k).mono
      fun _ hp _ _ _ => hp))
  · exact tendsto_atTop.2 fun k => lift (deep hv k)
  · exact lift (full m v (Eventually.of_forall fun _ _ hw _ => hw))
  · have hp := beta_pos m
    refine ⟨beta m / 2, half_pos hp, ?_⟩
    have dep : ∀ᶠ x in (U : Filter (ℕ × Node)), 1 ≤ x.2.depth := lift (deep hv 1)
    have core : ∀ᶠ x in (U : Filter (ℕ × Node)),
        0 ≤ v x.1 x.2 ∧ beta m ≤ ((x.2.depth:ℝ)+1)*v x.1 x.2 :=
      lift (full m v (hv.mono fun _ b w hw h => ⟨(b w hw).1,h⟩))
    filter_upwards [dep,core] with x hx h
    nlinarith [show (1:ℝ) ≤ x.2.depth by exact_mod_cast hx]

end OAI.NumberTheory.Langlands.LatticeModifications.Walk
