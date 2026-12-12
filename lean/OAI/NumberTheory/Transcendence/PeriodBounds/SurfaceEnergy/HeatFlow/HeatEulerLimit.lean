module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatImplicitEuler
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Implicit Euler limit and variational inequality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

lemma grid_estimates {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    |⌊t / τ⌋₊ * τ - t| ≤ τ ∧ |⌈t / τ⌉₊ * τ - t| ≤ τ := by
  have h : 0 ≤ t / τ := by positivity
  have f := (le_div_iff₀ hτ).mp (Nat.floor_le h)
  have f' := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t/τ))
  have c := (div_le_iff₀ hτ).mp (Nat.le_ceil (t/τ))
  have c' := (lt_div_iff₀ hτ).mp (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one h))
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

def tick (τ t : ℝ) : ℕ := ⌊t / τ⌋₊

lemma small_pos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
lemma tick_cast_tendsto {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun τ => (tick τ t : ℝ) * τ) (𝓝[>] 0) (𝓝 t) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (small_pos.mono fun τ hτ => by rw [Real.dist_eq]; exact (grid_estimates hτ ht).1)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))

private lemma fourth {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (hp : ∀ i, 0 ≤ f i) (h : ∀ᶠ i in l, (f i ^ 2)^2 ≤ g i)
    (hg : Tendsto g l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  have r := (squeeze_zero' (.of_forall fun i => sq_nonneg _) h hg).sqrt.sqrt
  simpa only [Real.sqrt_sq (sq_nonneg _), fun i => Real.sqrt_sq (hp i),Real.sqrt_zero] using r

namespace ConvexCost

variable {Q : Type*} [MetricSpace Q] [Space Q] (F : ConvexCost Q)

def limit (x : Q) (t : ℝ) : Q :=
  haveI : Nonempty Q := ⟨x⟩
  limUnder (𝓝[>] 0) fun τ => F.grid τ x (tick τ t)

variable [CompleteSpace Q] {x y : Q} {t s τ : ℝ} (hx : x ∈ F.dom)
include hx

-- Cauchy via product filter.
lemma tendsto (ht : 0 ≤ t) : Tendsto (fun τ => F.grid τ x (tick τ t)) (𝓝[>] 0) (𝓝 (F.limit x t)) := by
  apply tendsto_nhds_limUnder
  rw [← cauchy_map_iff_exists_tendsto]
  rw [cauchy_map_iff, tendsto_uniformity_iff_dist_tendsto_zero]
  refine ⟨inferInstance, fourth (fun _ => dist_nonneg)
    ((small_pos.prod_mk small_pos).mono fun _ h => F.compare h.1 hx h.2 _ _) ?_⟩
  let l := 𝓝[>] (0 : ℝ)
  have id0 : Tendsto (fun τ => τ) l (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have a := (tick_cast_tendsto ht).comp (tendsto_fst (g := l))
  have b := (tick_cast_tendsto ht).comp (tendsto_snd (f := l))
  simpa using ((((a.sub b).pow 2).add (a.mul (id0.comp tendsto_fst))).add
    (b.mul (id0.comp tendsto_snd))).const_mul ((2 * F.val x)^2)

lemma error (ht : 0 ≤ t) (hτ : 0 < τ) (n : ℕ) :
    (dist (F.grid τ x n) (F.limit x t) ^ 2)^2 ≤ (2 * F.val x)^2 *
      ((n * τ - t)^2 + n * τ * τ) := by
  rw [← add_zero ((n * τ - t)^2 + _), ← mul_zero t]
  have b := tick_cast_tendsto ht
  exact le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.dist (F.tendsto hx ht)).pow _).pow _)
    (((((tendsto_const_nhds.sub b).pow _).add tendsto_const_nhds).add
      (b.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))).const_mul _)
    (small_pos.mono fun _ h => F.compare hτ hx h _ _)

lemma continuous : ContinuousOn (F.limit x) (Ici 0) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine fourth (fun _ => dist_nonneg) (g := fun s => (2 * F.val x)^2 * (s - t)^2) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← add_zero ((s - t)^2), ← mul_zero s]
    have a := tick_cast_tendsto hs
    exact le_of_tendsto_of_tendsto
      ((((F.tendsto hx hs).dist tendsto_const_nhds).pow _).pow _)
      ((((a.sub_const _).pow _).add (a.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))).const_mul _)
      (small_pos.mono fun _ h => F.error hx ht h _)
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using ((tendsto_id (x := 𝓝 t)).sub_const t).pow 2 |>.const_mul ((2 * F.val x)^2)

lemma uniform (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ n : ℕ, |n * τ - t| ≤ τ →
      dist (F.grid τ x n) (F.limit x t) < ε := by
  have c : ContinuousAt (fun τ => (2 * F.val x)^2 * (τ^2 + (τ+T)*τ)) 0 := by fun_prop
  filter_upwards [small_pos, (c.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (a := (ε^2)^2) (by simpa using pow_pos (pow_pos hε 2) 2))] with τ hp hc t ht n hn
  obtain ⟨lo,hi⟩ := abs_le.mp hn
  rw [← sq_lt_sq₀ dist_nonneg hε.le, ← sq_lt_sq₀ (sq_nonneg _) (sq_nonneg _)]
  exact (F.error hx ht.1 hp n).trans_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (add_le_add (sq_le_sq' lo hi) (mul_le_mul_of_nonneg_right
      ((sub_le_iff_le_add.mp hi).trans (by gcongr; exact ht.2)) hp.le)) (sq_nonneg _)) hc)

lemma zero : F.limit x 0 = x := by
  have h := F.tendsto hx (le_refl 0)
  simp only [tick, zero_div, Nat.floor_zero, grid_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

lemma limit_mem (ht : 0 ≤ t) : F.limit x t ∈ F.dom :=
  (F.epi.mem_of_tendsto ((F.tendsto hx ht).prodMk_nhds tendsto_const_nhds)
    (small_pos.mono fun _ h => ⟨F.mem h hx _,F.bound h hx _⟩)).1

/-- Final-cost bound by passing the grid variational inequality to the limit. -/
lemma limit_interval (hs : 0 ≤ s) (hst : s ≤ t) (hy : y ∈ F.dom) :
    dist (F.limit x t) y ^ 2 / 2 + (t-s) * F.val (F.limit x t) ≤
      dist (F.limit x s) y ^ 2 / 2 + (t-s) * F.val y := by
  rcases hst.eq_or_lt with rfl|h
  · simp
  have ht := hs.trans hst
  have b := (tick_cast_tendsto ht).sub (tick_cast_tendsto hs)
  have c := (tick_cast_tendsto hs).eventually_lt (tick_cast_tendsto ht) h
  rw [← le_sub_iff_add_le', ← le_div_iff₀' (sub_pos.mpr h)]
  have d {v} (hv : 0 ≤ v) := (((F.tendsto hx hv).dist (tendsto_const_nhds (x := y))).pow 2).div_const 2
  refine (F.epi.mem_of_tendsto ((F.tendsto hx ht).prodMk_nhds
    ((((d hs).add (b.mul_const _)).sub (d ht)).div b (sub_pos.mpr h).ne')) ?_).2
  filter_upwards [small_pos,c] with τ hτ hc
  refine ⟨F.mem hτ hx _,(le_div_iff₀' (sub_pos.mpr hc)).mpr ?_⟩
  have ij : tick τ s ≤ tick τ t := Nat.floor_mono (by gcongr)
  linear_combination F.interval hτ hx hy ij / 2

lemma antitone : AntitoneOn (fun t => F.val (F.limit x t)) (Ici 0) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl|h
  · exact le_rfl
  have a := F.limit_interval hx hs hst (F.limit_mem hx hs)
  rw [dist_self] at a
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linear_combination a + sq_nonneg (dist (F.limit x t) (F.limit x s)) / 2

lemma integral (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => F.val (F.limit x r)) volume s t :=
  ((F.antitone hx).mono (by rw [uIcc_of_le hst]; exact fun _ hr => hs.trans hr.1)).intervalIntegrable

omit hx in
private lemma chain_short (P : ℝ → ℝ → Prop)
    (trans : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c → P a b → P b c → P a c)
    {δ : ℝ} (hδ : 0 < δ) (short : ∀ a b, 0 ≤ a → a ≤ b → b - a ≤ δ → P a b)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    P s t := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/δ)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing s with
  | zero => simp only [Nat.cast_zero,zero_mul] at hn; linarith
  | succ n ih =>
    by_cases h : t-s ≤ δ
    · exact short s t hs hst h
    push_cast at hn
    exact trans s (s+δ) t hs (by linarith) (by linarith)
      (short _ _ hs (by linarith) (by linarith))
      (ih (by positivity) (by linarith) (by linarith))

lemma evi (hs : 0 ≤ s) (hst : s ≤ t) (hy : y ∈ F.dom) :
    dist (F.limit x t) y ^ 2 / 2 + (∫ r in s..t, F.val (F.limit x r)) ≤
      dist (F.limit x s) y ^ 2 / 2 + (t-s) * F.val y := by
  let D t := dist (F.limit x t) y ^ 2 / 2
  let J t := F.val (F.limit x t)
  let P (δ a b : ℝ) := D b + (∫ r in a..b, J r) ≤ D a + (b-a) * F.val y + δ * (J a - J b)
  suffices P 0 s t by simpa only [P,D,J,zero_mul,add_zero] using this
  refine ge_of_tendsto (tendsto_const_nhds.add
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _))
    (small_pos.mono fun δ hδ => chain_short (P δ) ?_ hδ ?_ hs hst)
  · intro a b c ha hab hbc h₁ h₂
    unfold P J at *
    rw [← intervalIntegral.integral_add_adjacent_intervals (F.integral hx ha hab)
      (F.integral hx (ha.trans hab) hbc)]
    linear_combination h₁ + h₂
  · intro a b ha hab hd
    have i := intervalIntegral.integral_mono_on hab (F.integral hx ha hab)
      (intervalIntegrable_const (c := J a))
      (fun r hr => F.antitone hx ha (ha.trans hr.1) hr.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at i
    have e := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr (F.antitone hx ha (ha.trans hab) hab))
    unfold P D J
    unfold J at i
    linear_combination F.limit_interval hx ha hab hy + i + e

end ConvexCost
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
