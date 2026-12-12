module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm.Mark
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.FieldConstruction
import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.Series
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Summing through the lift

Use that unit monomials preserve convergence, and that
in the convergent case convergence is uniform.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice PeriodBounds Tensor Puiseux PriceSelection
open Filter Topology MeasureTheory

variable {p : ℕ} [Fact p.Prime]
  {I J : Type} [Fintype J] {u : Ultrafilter I} {seq : I → J → ℂ_[p]}

variable [PadicSchanuel.LocalWeights.HasFullValueGroup]
local notation "lower" => WithAbs.equiv (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (F := ℂ))

local instance : IsUltrametricDist SpreadDescent :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (fun x y => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ultrametric (lower x) (lower y))

variable {N : Type}

omit [PadicSchanuel.LocalWeights.HasFullValueGroup] in
private theorem tail {K : Type} [NormedAddCommGroup K] [IsUltrametricDist K]
    [CompleteSpace K] {f : N → K} (hf : Summable f)
    (s : Finset N) {r : ℝ} (hr : 0 ≤ r) (h : ∀ n ∉ s, ‖f n‖ ≤ r) :
    ‖∑' n, f n - ∑ n ∈ s, f n‖ ≤ r := by
  rw [← hf.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  cases isEmpty_or_nonempty {n // n ∉ s}
  · simpa
  · exact IsUltrametricDist.norm_tsum_le_of_forall_le fun n => h n.val n.property

variable {D : LocalUltralimit p u}

/-- Termwise comparison of sums if the terms vanish uniformly and with
the same norms upstairs. -/
private theorem through {f : N → SpreadDescent} {g : I → N → ℂ_[p]}
    (hf : Summable f) (hg : ∀ i, Summable (g i)) (hn : ∀ i n, ‖g i n‖ = ‖f n‖)
    (h : ∀ n, D.R (lower (f n)) (fun i => g i n)) :
    D.R (lower (∑' n, f n)) (fun i => ∑' n, g i n) := by
  let := D.complete
  obtain ⟨x,hx⟩ := D.total (lower (∑' n, f n))
  refine D.congr hx (Metric.tendsto_nhds.mpr fun r hr => ?_)
  have hset := mem_cofinite.mp ((tendsto_zero_iff_norm_tendsto_zero.mp
    hf.tendsto_cofinite_zero).eventually (ge_mem_nhds (half_pos hr)))
  let s := hset.toFinset
  have hsmall (n) (hs : n ∉ s) : ‖f n‖ ≤ r/2 := by simpa [s] using hs
  have eq : D.R (lower (∑ n ∈ s, f n)) (fun i => ∑ n ∈ s, g i n) := by
    rw [map_sum]; exact D.sum s h
  have lim : Tendsto (fun i => ‖x i - ∑ n ∈ s, g i n‖) u
      (𝓝 ‖∑' n, f n - ∑ n ∈ s, f n‖) := by
    have H := D.norm' (D.sub hx eq)
    rw [← map_sub] at H; exact H
  filter_upwards [lim.eventually (gt_mem_nhds ((tail hf s (by positivity) hsmall).trans_lt
    (half_lt_self hr)))] with i hi

  rw [dist_zero_right,norm_norm,
    ← sub_add_sub_cancel (x i) (∑ n ∈ s, g i n) (∑' n, g i n)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hi ?_)
  rw [norm_sub_rev]
  exact (tail (hg i) s (r := r/2) (by positivity) (by simpa only [hn])).trans_lt
    (half_lt_self hr)

private theorem power {a : ℂ} {x : I → ℂ_[p]}
    (ha : a ≠ 0) (hx : D.R a x) (m : ℤ) :
    D.R (a ^ m) (fun i => (x i) ^ m) := by
  have nat (n : ℕ) : D.R (a ^ n) (fun i => (x i) ^ n) := by
    induction n with
    | zero => simp only [pow_zero]; exact D.one
    | succ n ih => simp only [pow_succ]; exact D.mul ih hx
  cases m with
  | ofNat n => exact nat n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact ((delugeClaim.2.1 D).inverse (pow_ne_zero _ ha) (nat _)).1

variable {phase : J → SpreadDescent} (h : Ringlet seq D phase)
include h

private theorem norm_phase (j) : ‖phase j‖ = 1 :=
  tendsto_nhds_unique (D.norm' (h.rel j)) (by simp [h.unit])

private theorem term_rep (a : ℂ_[p]) (m : J → ℤ) :
    D.R (lower (glaze D.lift a * mon phase m)) (fun i => a * mon (seq i) m) := by
  rw [map_mul]
  refine D.mul (x := fun _ => a) (y := fun i => mon (seq i) m) (D.const a) ?_
  simp only [mon,map_prod,map_zpow₀]
  exact D.prod (x := fun i j => seq i j ^ m j) _ fun j =>
    power ((map_ne_zero_iff _ (lower).injective).mpr
      (norm_ne_zero_iff.mp (by rw [norm_phase h]; norm_num))) (h.rel j) (m j)

variable {X : Type} (c : N → X → ℂ_[p]) (m : N → J → ℤ)
open scoped Classical in
private def cut (n : N) (x : X) : ℂ_[p] :=
  if Tendsto (fun a => ‖c a x‖) cofinite (𝓝 0) then c n x else 0

omit h [PadicSchanuel.LocalWeights.HasFullValueGroup] in
private theorem cut_sum {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (f : N → ℂ_[p] → K) (hf : ∀ n a, ‖f n a‖ = ‖a‖) (x : X) :
    HasSum (fun n => f n (cut c n x)) (∑' n, f n (c n x)) := by
  have s : Summable (fun n => f n (c n x)) ↔ Tendsto (fun a => ‖c a x‖) cofinite (𝓝 0) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero]
    simp [hf]
  unfold cut
  by_cases h : Tendsto (fun a => ‖c a x‖) cofinite (𝓝 0)
  · simpa [h] using (s.mpr h).hasSum
  · rw [tsum_eq_zero_of_not_summable (s.not.mpr h)]
    have z n : f n 0 = 0 := norm_eq_zero.mp (by rw [hf]; simp)
    simp [h,z]

omit h [PadicSchanuel.LocalWeights.HasFullValueGroup] in
private theorem norm_term (z : J → ℂ_[p]) (hz : ∀ j, ‖z j‖ = 1) (n : N) (a) :
    ‖a * mon z (m n)‖ = ‖a‖ := by
  simp [mon,norm_prod,hz]

private theorem norm_lift_term (n : N) (a) :
    ‖glaze D.lift a * mon phase (m n)‖ = ‖a‖ := by
  simp [mon,norm_prod,norm_phase h,norm_glaze]

omit h [PadicSchanuel.LocalWeights.HasFullValueGroup] in
private theorem cut_run (z : J → ℂ_[p]) (hz : ∀ j, ‖z j‖ = 1) (x) :
    HasSum (fun n => cut c n x * mon z (m n)) (run c m z x) :=
  cut_sum c _ (norm_term m z hz) x

private theorem cut_lift (x) :
    HasSum (fun n => glaze D.lift (cut c n x) * mon phase (m n))
      (∑' n, glaze D.lift (c n x) * mon phase (m n)) := by
  let := D.complete
  exact cut_sum c _ (norm_lift_term h m) x

private theorem rel_lift (x) :
    D.R (lift c m D phase x) (fun i => run c m (seq i) x) := by
  simp only [lift, ← (cut_lift h c m x).tsum_eq,
    ← fun i => (cut_run c m _ (h.unit i) x).tsum_eq]
  refine through (cut_lift h c m x).summable
    (fun i => (cut_run c m _ (h.unit i) x).summable)
    (fun i n => by rw [norm_lift_term h,norm_term _ _ (h.unit i)])
    (fun n => term_rep h _ _)

variable [Finite X] [Nonempty X] {t : ℝ} (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ_[p] t) (L : Layout Plane X)

private theorem finite_le (s : Finset N) (z : J → ℂ_[p]) (hz : ∀ j, ‖z j‖ = 1) :
    P.ρ L (fun x => ∑ n ∈ s, c n x * mon z (m n)) ≤
      (D.lift.up P).ρ L (fun x =>
        lower (∑ n ∈ s, glaze D.lift (c n x) * mon phase (m n))) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  apply h.mark P L c m s z hz
  exact (D.up_lim P L (fun x => by
    rw [map_sum]
    exact D.sum s fun n => term_rep h _ _)).eventually (ge_mem_nhds hr)

private theorem upper (z : J → ℂ_[p]) (hz : ∀ j, ‖z j‖ = 1) :
    P.ρ L (run c m z) ≤ (D.lift.up P).ρ L (lift c m D phase) := by
  refine le_of_tendsto_of_tendsto' ((P.continuous L).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun x => cut_run c m z hz x))
    ((continuous_cost_down (.frost .full) (D.lift.up P) L).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun x => cut_lift h c m x))
    (fun s => finite_le h (cut c) m P L s z hz)

omit h [PadicSchanuel.LocalWeights.HasFullValueGroup] in
public theorem flow : Flow := by
  intro p _ _ I J _ u seq D phase h N X c m
  refine ⟨rel_lift h c m, ?_⟩
  intro _ _ _ P L
  exact ⟨h.unit, upper h c m P L, LocalUltralimit.up_lim _ P L (rel_lift h c m)⟩

end OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm
