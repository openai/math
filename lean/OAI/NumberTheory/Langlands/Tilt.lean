module

public import OAI.NumberTheory.Langlands.Tilt.Ring

import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial

/-!
# Topology of the tilt

On bounded subsets the norm uniformity coincides with the one induced
from the product. We show uniform continuity of each coordinate on balls,
that coordinates give a topological embedding, and completeness.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tilt

open Filter Topology ArithmeticGeometry.Langlands.PadicAlg IsUltrametricDist

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]

public lemma norm_val_pow_eq_norm (x : Tilt p A) (n : ℕ) :
    ‖x.val n‖ ^ p ^ n = ‖x‖ := by
  rw [← norm_val_zero, ← val_pow_p_pow x n 0, zero_add, norm_pow_eq]

private lemma val_sub_le (x y : Tilt p A) (n : ℕ) {r : ℝ}
    (hx : ‖x.val n‖ ≤ r) (hy : ‖y.val n‖ ≤ r) :
    ‖(x-y).val n‖ ≤ r := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) ((norm_nonneg _).trans hx)
    (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
  rw [norm_val_pow_eq_norm, sub_eq_add_neg]
  apply (norm_add_le_max _ _).trans
  rw [norm_neg, ← norm_val_pow_eq_norm x n, ← norm_val_pow_eq_norm y n]
  exact max_le (by gcongr) (by gcongr)

private lemma bound {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x y : X} {r : ℝ} (h : ‖x-y‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x‖ ≤ r := by
  rw [← sub_add_cancel x y]
  exact (norm_add_le_max _ _).trans (max_le h hy)

public lemma coord_close_iff (x y : Tilt p A) (n : ℕ) {r : ℝ} (hy : ‖y.val n‖ ≤ r) :
    ‖x.val n - y.val n‖ ≤ (p : ℝ)⁻¹ * r ↔ dist x y ≤ ((p : ℝ)⁻¹ * r) ^ p ^ n := by
  have hr := (norm_nonneg _).trans hy
  have hr' := mul_le_of_le_one_left hr (pinv_lt_one p).le
  rw [dist_eq_norm, ← norm_val_pow_eq_norm (x-y) n,
    pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity)
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have close (h : ‖(x-y).val n‖ ≤ r) :
      ‖x.val n - y.val n - (x-y).val n‖ ≤ (p : ℝ)⁻¹ * r := by
    have a := norm_val_add_sub_le (x-y) y n
    rw [sub_add_cancel] at a
    rw [sub_sub, add_comm]
    exact a.trans (mul_le_mul_of_nonneg_left (max_le h hy) (inv_pos_real p).le)
  constructor
  · intro h
    have a := close (val_sub_le x y n (bound (h.trans hr') hy) hy)
    exact bound ((norm_sub_rev _ _).trans_le a) h
  · intro h
    exact bound (close (h.trans hr')) h

private def rad (y : Tilt p A) (n : ℕ) : ℝ := max 1 ‖y.val n‖

omit [IsUltrametricDist A] [NormOneClass A] [CompleteSpace A] in
private lemma rad_pow (y : Tilt p A) (n k : ℕ) : rad y (n+k) ^ p ^ k = rad y n := by
  unfold rad
  rw [← val_pow_p_pow y k n, norm_pow_eq]
  rcases le_total 1 ‖y.val (n+k)‖ with h|h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg _) h), one_pow]

private lemma rad_pow' (y : Tilt p A) (n : ℕ) : rad y n ^ p ^ n = max 1 ‖y‖ := by
  have h := rad_pow y 0 n
  rwa [zero_add, show rad y 0 = max 1 ‖y‖ by simp [rad]] at h

private lemma rad_le (y : Tilt p A) (n : ℕ) : rad y n ≤ max 1 ‖y‖ := by
  rw [← rad_pow' y n]
  exact le_self_pow₀ (le_max_left _ _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

public lemma uniformContinuousOn_val (M : ℝ) (n : ℕ) :
    UniformContinuousOn (fun x : Tilt p A => x.val n) {x | ‖x‖ ≤ M} := by
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε => ?_
  have hp := inv_pos_real p
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le (pinv_lt_one p)
  have tend : Tendsto (fun k : ℕ => (p : ℝ)⁻¹ ^ (k+1) * max 1 M) atTop (𝓝 0) := by
    simpa using (ht.comp (tendsto_add_atTop_nat 1)).mul_const (max 1 M)
  obtain ⟨k, hk⟩ := (tend.eventually (gt_mem_nhds hε)).exists
  refine ⟨(p : ℝ)⁻¹ ^ p ^ (n+k), pow_pos hp _, fun x _ y hy hxy => ?_⟩
  have hr : 1 ≤ rad y (n+k) := le_max_left _ _
  have hyr : ‖y.val (n+k)‖ ≤ rad y (n+k) := le_max_right _ _
  have hc := (coord_close_iff x y (n+k) hyr).mpr (hxy.le.trans (by
    gcongr; exact le_mul_of_one_le_right hp.le hr))
  rw [dist_eq_norm, ← val_pow_p_pow x k, ← val_pow_p_pow y k]
  refine (norm_pow_pow_sub_le p k hyr hc).trans_lt (lt_of_le_of_lt ?_ hk)
  rw [rad_pow]
  exact mul_le_mul_of_nonneg_left ((rad_le y n).trans (max_le_max le_rfl hy)) (by positivity)

@[fun_prop]
public lemma continuous_val (n : ℕ) : Continuous (fun x : Tilt p A => x.val n) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨M, hM⟩ := exists_gt ‖x‖
  exact (uniformContinuousOn_val M n).continuousOn.continuousAt
    ((continuous_norm.tendsto x) (ge_mem_nhds hM))

@[fun_prop]
public lemma continuous_sharp : Continuous (sharp : Tilt p A → A) :=
  continuous_val _

private lemma tendsto_of_coord {ι : Type*} {l : Filter ι} {f : ι → Tilt p A} {y : Tilt p A}
    (h : ∀ n, Tendsto (fun i => (f i).val n) l (𝓝 (y.val n))) :
    Tendsto f l (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := inv_pos_real p
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le (pinv_lt_one p)
  have hpt := tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt
  have tend : Tendsto (fun k : ℕ => (p : ℝ)⁻¹ ^ p ^ k * max 1 ‖y‖) atTop (𝓝 0) := by
    simpa using (ht.comp hpt).mul_const (max 1 ‖y‖)
  obtain ⟨n, hn⟩ := (tend.eventually (gt_mem_nhds hε)).exists
  have hr : 0 < rad y n := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [Metric.tendsto_nhds.mp (h n) _ (mul_pos hp hr)] with i hi
  rw [dist_eq_norm] at hi
  refine ((coord_close_iff _ _ _ (r := rad y n) (le_max_right _ _)).mp hi.le).trans_lt ?_
  rw [mul_pow, rad_pow']
  exact hn

public lemma isEmbedding_val : IsEmbedding (val : Tilt p A → ℕ → A) where
  toIsInducing := by
    refine isInducing_iff_nhds.mpr fun y => le_antisymm ?_ ?_
    · exact map_le_iff_le_comap.mp ((continuous_pi continuous_val).tendsto y)
    · rw [← tendsto_id']
      exact tendsto_of_coord (fun n => ((continuous_apply n).tendsto _).comp tendsto_comap)
  injective _ _ h := ext (congrFun h)

public instance : CompleteSpace (Tilt p A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨M, hM⟩ := hu.isBounded_range.exists_norm_le
  have hb (i : ℕ) := hM _ (Set.mem_range_self i)
  have hc (n : ℕ) : CauchySeq (fun i => (u i).val n) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
      (uniformContinuousOn_val (p := p) (A := A) M n) ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hu δ hδ
    exact ⟨N, fun i hi => hd _ (hb i) _ (hb N) (hN i hi)⟩
  choose y hy using fun n => cauchySeq_tendsto_of_complete (hc n)
  refine ⟨⟨y, fun n => tendsto_nhds_unique ?_ (hy n)⟩, tendsto_of_coord hy⟩
  simpa only [val_pow_p] using (hy (n+1)).pow p

end OAI.NumberTheory.Langlands.Tilt
