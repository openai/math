module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryEnergy

/-!
# Symmetric comparison with signed distances

Section C6. A variant route through a mixed-increments inequality:
on a box of data varying independently along fixed segments,
the fee has increasing differences after subtracting off an
appropriate scalar quadratic.

Think of four tuples of data:
* unrestricted endpoints a and d;
* tuple b partway from a to d (fraction t depending on the port);
* tuple c partway from d to a (same fraction).

Follow the paths a→b (low), c→d (high), on parallel tracks.
Comparison through a fixed scalar solution stretching between
them bounds the difference in rates. We use a finite configuration
condition (little squares with one fully stretched diagonal)
to prove this via the CAT bound directly.

Works also when t can exceed 1/2; note that the scalar discrepancy
in the result then needs to be signed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {X : Type*} [MetricSpace X]

structure Plank (a b c d : X) (v e : ℝ) : Prop where
  length : dist a b = v
  far : dist c d = v
  gap : dist a c = e
  opposite : dist b d = e
  diag : dist a d = v + e

variable [Space X]

namespace Plank
variable {a b c d : X} {v e : ℝ}

theorem tail (h : Plank a b c d v e) (t : I) :
    Plank (chord a b t) b (chord c d t) d ((1 - (t : ℝ))*v) e := by
  have z : dist (chord a b t) d = (1 - (t : ℝ))*v + e := by
    have u := dist_triangle (chord a b t) b d
    have l := dist_triangle a (chord a b t) d
    rw [dist_chord_right,h.length,h.opposite] at u
    rw [h.diag,dist_comm a,dist_chord_left,h.length] at l
    linarith
  refine ⟨by rw [dist_chord_right,h.length], by rw [dist_chord_right,h.far], ?_, h.opposite,z⟩
  have w := dist_triangle (chord a b t) (chord c d t) d
  rw [z,dist_chord_right,h.far] at w
  have p := dist_chord_le a b c d t
  rw [h.gap,h.opposite] at p
  linarith

theorem shear (h : Plank a b c d v e) (p q : X) :
    cross c d c q - cross a b a p ≤ v * (dist p q - e) := by
  rw [cross_add _ _ _ _ p]
  have hv : 0 ≤ v := h.length ▸ dist_nonneg
  have he : 0 ≤ e := h.gap ▸ dist_nonneg
  obtain ⟨t,hl,hr⟩ : ∃ t : I, (t : ℝ) * dist a d = v ∧ (1-(t : ℝ)) * dist a d = e := by
    rw [h.diag]
    rcases (add_nonneg hv he).eq_or_lt with z|z
    · exact ⟨0, by norm_num; constructor <;> linarith⟩
    refine ⟨⟨v/(v+e),div_nonneg hv z.le,(div_le_one z).mpr (le_add_of_nonneg_right he)⟩, ?_⟩
    simp [sub_mul,div_mul_cancel₀ _ z.ne']
  have k := add_le_add (cn a d t p) (cn d a t p)
  rw [← show b = chord a d t from eq_chord (by rw [dist_comm,h.length,hl]) (by rw [h.opposite,hr]),
      ← show c = chord d a t from eq_chord (by rw [h.far,dist_comm,hl]) (by rw [dist_comm,h.gap,dist_comm,hr]),
      dist_comm d] at k
  have m := cross_le c d p q
  rw [h.far] at m
  simp only [cross, dist_self, dist_comm d c, h.far, dist_comm b a, h.length, dist_comm _ p] at m ⊢
  linear_combination m + k/2 - congrArg₂ (· * ·) hr hl

end Plank

variable [WSpace X] [CompleteSpace X] [DiskSpace X] [MeromorphicJets.ImmersionExistence]
  [IsSurface S] [CompactSpace S] {ι : Type}
  {P : ι → Port S} {a b c d : ι → X} {v e : ι → ℝ}

local notation "μ" => OAI.Analysis.Harmonic.circleMeasure

theorem Legal.shear_flux [Finite ι] (hp : Legal P)
    (h : ∀ i, Plank (a i) (b i) (c i) (d i) (v i) (e i))
    {f g : S → X} (hf : Filled P a f) (hg : Filled P c g) (i : ι) :
    flux g (P i) (c i) (d i) - flux f (P i) (a i) (b i) ≤ v i * influx P e i := by
  apply le_of_tendsto ((hg.rim_limit hp i _).sub (hf.rim_limit hp i _))
  obtain ⟨w,hw,k⟩ := hp.buffer
  filter_upwards [Ioc_mem_nhdsGT hw] with s hs
  have width := (k.width hw i).mono hs.1 hs.2
  have r := hp.filled e
  have cir := width.continuous_rim le_rfl
  have k₁ : Integrable (fun z => cross (a i) (b i) (a i) (f ((P i).read s z)) / s) μ :=
    loop_integrable ((continuous_cross continuous_const continuous_const continuous_const
      (hf.continuous.comp cir)).div_const _)
  have k₂ : Integrable (fun z => cross (c i) (d i) (c i) (g ((P i).read s z)) / s) μ :=
    loop_integrable ((continuous_cross continuous_const continuous_const continuous_const
      (hg.continuous.comp cir)).div_const _)
  rw [← mul_sub, ← integral_sub k₂ k₁, rim_influx hp r width]
  calc
    _ ≤ 2 * Real.pi * ∫ z, v i * (SurfaceEnergy.fill P e ((P i).read s z) - e i) / s ∂μ := by
      apply mul_le_mul_of_nonneg_left _ Real.two_pi_pos.le
      apply integral_mono (k₂.sub k₁) (loop_integrable
        ((continuous_const.mul ((r.continuous.comp cir).sub continuous_const)).div_const _))
      intro z
      rw [Pi.sub_apply,← sub_div]
      apply div_le_div_of_nonneg_right _ hs.1.le
      exact ((h i).shear _ _).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hf.compare hp hg r (fun j => (h j).gap.le)
          _ (width.read_bay le_rfl z)) _) ((h i).length ▸ dist_nonneg))
    _ = _ := by rw [integral_div, integral_const_mul]; ring

-- Compare `Rate.compare`; here a one-sided estimate.
theorem Legal.plank [Nonempty X] [PureSpace X] [Fintype ι]
    (hp : Legal P) (h : ∀ i, Plank (a i) (b i) (c i) (d i) (v i) (e i)) :
    fee P b - fee P d - (fee P a - fee P c) ≤ v ⬝ᵥ influx P e := by
  let M := v ⬝ᵥ influx P e
  have r := hp.rates X
  have k := image_le_of_deriv_right_le_deriv_boundary
    ((r.cont r.solve a b).sub (r.cont r.solve c d))
    (f' := fun _ => _) (fun t ht =>
      (r.right a b ht (hp.filled _)).sub (r.right c d ht (hp.filled _)))
    (B := fun t => M*t + (fee P a - fee P c)) (by simp)
    (by fun_prop) (B' := fun _ => M)
    (fun t _ => (((hasDerivAt_id' t).const_mul M).congr_deriv (mul_one _)).hasDerivWithinAt.add_const _)
  apply sub_le_iff_le_add.mpr
  suffices _ from by simpa using k this (right_mem_Icc.mpr zero_le_one)
  intro t ht
  rw [← sub_div, neg_sub_neg, div_le_iff₀' (sub_pos.mpr ht.2)]
  unfold M
  rw [tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  conv_rhs => rw [← coe_step ⟨ht.1,ht.2.le⟩]
  exact hp.shear_flux (fun j => (h j).tail _) (hp.filled _) (hp.filled _) i

variable [Fresh]

omit [MeromorphicJets.ImmersionExistence] in
theorem Legal.fee_parity [Fintype ι] (hp : Legal P) (v e : ι → ℝ) :
    (fee P (e - v) - fee P (e + v)) / 2 = v ⬝ᵥ influx P e := by
  have w := Fresh.scalar hp
  have symm (a b : ι → ℝ) : a ⬝ᵥ influx P b = b ⬝ᵥ influx P a := by
    simpa [dotProduct,tsum_fintype] using w.reciprocity a b
  have val (a : ι → ℝ) : fee P a = -(a ⬝ᵥ influx P a) / 2 := by
    simpa [dotProduct,tsum_fintype] using w.value a
  rw [val, val, sub_dotProduct, add_dotProduct, symm e (e-v), symm v (e-v),
    symm e (e+v), symm v (e+v)]
  simp only [sub_dotProduct, add_dotProduct, symm e v]
  ring

theorem Legal.paired [Nonempty X] [PureSpace X] [Finite ι] (hp : Legal P) (a b : ι → X) (t : ι → I) :
    fee P (fun i => chord (a i) (b i) (t i)) + fee P (fun i => chord (b i) (a i) (t i)) -
      fee P a - fee P b ≤
    (fee P (fun i => (1 - 2 * (t i : ℝ)) * dist (a i) (b i)) -
      fee P (fun i => dist (a i) (b i))) / 2 := by
  let := Fintype.ofFinite ι
  let v i := (t i : ℝ) * dist (a i) (b i)
  let e i := (1 - (t i : ℝ)) * dist (a i) (b i)
  rw [show (fun i => (1 - 2 * (t i : ℝ)) * dist (a i) (b i)) = e - v by ext; simp [e,v]; ring,
      show (fun i => dist (a i) (b i)) = e + v by ext; simp [e,v]; ring, hp.fee_parity]
  refine le_trans (le_of_eq ?_) (hp.plank
    (a := a) (b := fun i => chord (a i) (b i) (t i))
    (c := fun i => chord (b i) (a i) (t i)) (d := b) (fun i => ?_))
  · ring
  · exact ⟨by rw [dist_comm,dist_chord_left], by rw [dist_chord_left,dist_comm],
      by rw [dist_comm,dist_chord_right,dist_comm], by rw [dist_chord_right],
      by unfold e v; ring⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
