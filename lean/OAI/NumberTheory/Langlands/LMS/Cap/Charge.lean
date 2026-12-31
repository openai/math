module

public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.LMS.ArithMix
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Local charges for the comparison

A solar version of J disintegration (not requiring auxiliary spaces of
directions), plus the band estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Cap

open Set _root_.Filter Topology MeasureTheory

variable {C : Ac.{0}} [Tensor C] [Rows C] {G S : LMS C} {A : Row C}
variable [JTheory.{0}] [G.Cone]

/-- Charge test on a band of fixed fractional thickness. No shift of
the input as an integrated random point is needed. -/
theorem test (r : Solar G S) (z w : S A) {x y : G A} {ε a : ℝ}
    (hy : y ∈ Icc x (shift x ε)) (ha : rk y - rk x = ε*a) (s : ℝ) :
    r.J y w - r.J y z - (r.J x w - r.J x z) ≤
      ε * (gap w (shift z s) + s * a) := by
  let u := w ⊔ shift z s
  have h := r.laws.increasing_diff hy.1 (show w ≤ u from le_sup_left)
  have k := r.laws.increasing_diff hy.2 (show shift z s ≤ u from le_sup_right)
  rw [r.laws.J_shift_left, r.laws.J_shift_left,
    r.laws.J_shift_right, r.laws.J_shift_right] at k
  have g : gap w (shift z s) = rk u - rk (shift z s) := by
    unfold u gap
    linarith [rk_sup_add_rk_inf w (shift z s)]
  rw [g]
  linear_combination h + k + s*ha

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L : Ω → LMS C} {d : Disintegration S μ L}
  {z w : S A} {f g : (i : Ω) → L i A}

omit [JTheory] in
theorem integrable_dist (hz : d.Rel z f) (hw : d.Rel w g) :
    Integrable (fun i => dist (f i) (g i)) μ := by
  have h := hz.integrable_dist_sq hw
  refine ((integrable_const (1:ℝ)).add h).mono' ?_ ?_
  · simpa [Function.comp_def, Real.sqrt_sq, dist_nonneg] using
      Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable
  · filter_upwards with i
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    nlinarith

private theorem lim (r : Solar G S) (x : G A) (z : S A) :
    Tendsto (fun t => pairing (r (dilate t x)) z / t) atTop (𝓝 (r.J x z)) := by
  have k := (r.laws.J_seq x z).add
    ((tendsto_const_nhds (x := dist z 0 ^ 2 / 2)).div_atTop tendsto_id)
  rw [add_zero] at k
  refine k.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [pairing, r.dist_zero, dist_dilate_zero _ ht]
  simp only [id_eq]
  ring

variable {r : Solar G S} {ρ : ∀ i, Solar G (L i)}

theorem avg (hr : ∀ x : G A, d.Rel (r x) (fun i => ρ i x))
    (x : G A) (hz : d.Rel z f) :
    Average μ (r.J x z) (fun i => (ρ i).J x (f i)) := by
  let F (t : ℝ) (i : Ω) := pairing (ρ i (dilate t x)) (f i) / t
  let J i := (ρ i).J x (f i)
  let b i := dist x 0 * dist (f i) 0
  have hb : Integrable b μ := (integrable_dist hz (d.rel_zero _)).const_mul _
  have hd : ∀ᶠ t in atTop, ∀ i, ‖F t i‖ ≤ b i := by
    filter_upwards [eventually_gt_atTop 0] with t ht i
    unfold F
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
    apply (div_le_iff₀ ht).mpr
    apply (abs_pairing_le ..).trans
    rw [(ρ i).dist_zero, dist_dilate_zero _ ht.le]
    unfold b
    exact le_of_eq (by ring)
  have av t : Average μ (pairing (r (dilate t x)) z / t) (F t) :=
    ((hr _).avg_pairing hz).div_const _
  have hl i : Tendsto (fun t => F t i) atTop (𝓝 (J i)) := lim ..
  have hm t := (av t).integrable.aestronglyMeasurable
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae _
    hm (Eventually.of_forall hl)) ?_, tendsto_nhds_unique
    (tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall hm)
      (hd.mono fun _ h => Eventually.of_forall h) hb (Eventually.of_forall hl)) ?_⟩
  · filter_upwards with i
    exact le_of_tendsto (hl i).norm (hd.mono fun _ h => h i)
  · simp_rw [(av _).integral_eq]
    exact lim r x z

theorem av_le (hr : ∀ x : G A, d.Rel (r x) (fun i => ρ i x))
    (hz : d.Rel z f) (hw : d.Rel w g)
    (x y : G A) {c : ℝ} {b : Ω → ℝ} (hb : Integrable b μ)
    (h : ∀ i, (ρ i).J y (g i) - (ρ i).J y (f i) -
      ((ρ i).J x (g i) - (ρ i).J x (f i)) ≤ c * b i) :
    r.J y w - r.J y z - (r.J x w - r.J x z) ≤ c * ∫ i, b i ∂μ := by
  have hi : Average μ (∫ i, b i ∂μ) b := ⟨hb, rfl⟩
  exact (((avg hr y hw).sub (avg hr y hz)).sub
    ((avg hr x hw).sub (avg hr x hz))).le (hi.const_mul _) (Eventually.of_forall h)

end OAI.NumberTheory.Langlands.LMS.Cap
