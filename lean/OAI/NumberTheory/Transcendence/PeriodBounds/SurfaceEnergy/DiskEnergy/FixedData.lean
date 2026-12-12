module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.EnergyVariation

/-!
# Freezing

*Arithmetic estimates* §C6 tangent pairing with frozen points. We get a finite
two-sided bound in terms of the potential (squared distances to
fixed points at depth t). Even a very weak Dini upper inequality
suffices. We'll use this bound for ultralimits.

The Dini argument here needs just one step in [0,1] (compare
Mathlib's more general fencing arguments).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

open Tangent

private theorem unlock (F : ℝ → ℝ) (M : ℝ) (hc : ContinuousOn F (Icc 0 1))
    (h : ∀ t ∈ Ico (0:ℝ) 1, ∀ ε : ℝ, 0 < ε →
      ∃ s ∈ Ioc (0:ℝ) 1, F (t+(1-t)*s) - F t < s*((1-t)*M + ε)) :
    F 1 - F 0 ≤ M := by
  refine le_of_forall_pos_lt_add fun ε he => ?_
  let G (r : ℝ) := F r - r * (M+ε)
  have hG : ContinuousOn G (Icc 0 1) := hc.sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨t,ht,min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)) hG
  have t1 : t = 1 := by
    by_contra hn
    have l := ht.2.lt_of_ne hn
    obtain ⟨s,hs,lt⟩ := h t ⟨ht.1,l⟩ ((1-t)*ε) (mul_pos (by linarith) he)
    have m : t+(1-t)*s ∈ Icc (0:ℝ) 1 := by
      constructor <;> nlinarith [ht.1,hs.1,hs.2]
    specialize min m
    dsimp [G] at min
    linarith
  subst t
  -- strict via h at 0
  obtain ⟨s,hs,lt⟩ := h 0 ⟨le_rfl,one_pos⟩ ε he
  simp only [sub_zero, one_mul, zero_add] at lt
  specialize min (Ioc_subset_Icc_self hs)
  dsimp [G] at min
  linarith

universe u
variable {ι : Type} {P : ι → Port S} {X : Type u} [MetricSpace X]

def circlePotential (p : Port S) (f : S → X) (t : ℝ) (x : X) :=
  ∫ z, dist x (f (p.read t z)) ^ 2 / t ∂OAI.Analysis.Harmonic.circleMeasure

def collarPotential (P : ι → Port S) (f : S → X) (t : ℝ) (a : ι → X) :=
  Real.pi * ∑' i, circlePotential (P i) f t (a i)

theorem circlePotential_diff {p : Port S} {t : ℝ} {f : S → X}
    (hc : Continuous (f ∘ p.read t)) (x y : X) :
    circlePotential p f t y - circlePotential p f t x =
      ∫ z, dist y (f (p.read t z)) ^ 2 / t - dist x (f (p.read t z)) ^ 2 / t ∂OAI.Analysis.Harmonic.circleMeasure :=
  (integral_sub
    (loop_integrable (((continuous_const.dist hc).pow 2).div_const _))
    (loop_integrable (((continuous_const.dist hc).pow 2).div_const _))).symm

theorem collarPotential_diff [Finite ι] (P : ι → Port S) (f : S → X) (t : ℝ) (a b : ι → X) :
    collarPotential P f t b - collarPotential P f t a =
      Real.pi * ∑' i, (circlePotential (P i) f t (b i) - circlePotential (P i) f t (a i)) := by
  let := Fintype.ofFinite ι
  simp only [collarPotential, tsum_fintype, Finset.sum_sub_distrib,mul_sub]

variable [Space X]

theorem collarPotential_cont [Finite ι] {f : S → X} {t : ℝ}
    (hc : ∀ i, Continuous (f ∘ (P i).read t)) (a b : ι → X) :
    Continuous (collarPotential P f t ∘ slide a b) := by
  let := Fintype.ofFinite ι
  simp only [Function.comp_def, collarPotential, tsum_fintype]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have hu : Continuous (Function.uncurry fun s z =>
      dist (slide a b s i) (f ((P i).read t z)) ^ 2 / t) :=
    (((((continuous_apply i).comp (continuous_slide a b)).comp continuous_fst).dist
      ((hc i).comp continuous_snd)).pow 2).div_const _
  simpa [circlePotential] using continuous_parametric_integral_of_continuous
    (μ := OAI.Analysis.Harmonic.circleMeasure) hu isCompact_univ

theorem tangentEstimate (x y q : X) (n : Tangent x) {d t : ℝ}
    (ht : 0 < t) (hd : dist (scale t⁻¹ (log x q)) n ≤ d) (s : I) :
    -2*s * (pair (log x y) n + dist x y * d) ≤
      dist (chord x y s) q ^ 2 / t - dist x q ^ 2 / t := by
  let v := scale t⁻¹ (log x q)
  have h := sub_pair_le v n (log x y)
  rw [size_log] at h
  replace h := h.trans (mul_le_mul_of_nonneg_left hd dist_nonneg)
  dsimp [v] at h
  rw [pair_scale_right _ _ (inv_nonneg.mpr ht.le), inv_mul_eq_div,
    sub_le_iff_le_add, div_le_iff₀ ht] at h
  have e := Tonic.cross_le_pair x (chord x y s) q
  rw [cross, dist_self, log_chord, pair_scale_left _ _ s.prop.1] at e
  replace e := e.trans (mul_le_mul_of_nonneg_left h s.prop.1)
  rw [← sub_div, le_div_iff₀ ht]
  linarith [sq_nonneg (dist (chord x y s) x)]

theorem Landfall.tangentEstimate {p : Port S} {f g : S → X} {x : X}
    (L : Landfall g p x) {d t : ℝ} (ht : 0 < t)
    (hc : Continuous (f ∘ p.read t))
    (hd : ∀ z, dist (scale t⁻¹ (log x (f (p.read t z)))) (normal g p x z) ≤ d)
    (y : X) (s : I) :
    (s:ℝ) * (-flux g p x y - 2*Real.pi*d*dist x y) ≤
      Real.pi * (circlePotential p f t (chord x y s) - circlePotential p f t x) := by
  have hpair := loop_integrable
    (continuous_pair (continuous_const (y := log x y)) L.continuous)
  have hpi := integral_mono
    ((hpair.add (integrable_const (dist x y * d))).const_mul (-2*(s:ℝ)))
    (loop_integrable ((((continuous_const.dist hc).pow 2).div_const t).sub
      (((continuous_const.dist hc).pow 2).div_const t)))
    (fun z => SurfaceEnergy.tangentEstimate x y _ _ ht (hd z) s)
  simp only [Pi.add_apply] at hpi
  rw [integral_const_mul, integral_add hpair (integrable_const _), integral_const,
    probReal_univ, one_smul] at hpi
  rw [L.flux_log,circlePotential_diff hc]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hpi Real.pi_pos.le)

variable [WSpace X]

structure Floe (P : ι → Port S) (J : (ι → X) → ℝ) : Prop where
  cont (a b : ι → X) : ContinuousOn (J ∘ slide a b) I
  shift {a : ι → X} {g : S → X} (hg : Filled P a g) (b : ι → X) {ε : ℝ} (he : 0 < ε) :
    ∃ s ∈ Ioc (0:ℝ) 1,
      J (slide a b s) - J a < s * (-(∑' i, flux g (P i) (a i) (b i)) + ε)

theorem Rates.variationalEstimate {J : (ι → Port S) → (ι → X) → ℝ} (h : Rates P J) :
    Floe P (J P) where
  cont := h.cont h.solve
  shift {a g} hg b {ε} he := by
    have hd : HasDerivWithinAt (J P ∘ slide a b)
        (-(∑' i, flux g (P i) (a i) (b i))) (Ici 0) 0 := h.value a b hg
    have k := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp hd.Ioi_of_Ici
    obtain ⟨s, hs, lt⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT one_pos)).and
      (k.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))).exists
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, slide_zero, sub_zero,
      div_lt_iff₀' hs.1] at lt
    exact ⟨s, hs, lt⟩

variable [IsSurface S] [CompactSpace S] [Finite ι]
  [CompleteSpace X] [DiskSpace X] [MeromorphicJets.ImmersionExistence] [Nonempty X]
  {J : (ι → X) → ℝ} {h C D t V : ℝ} {a b c : ι → X} {f : S → X}

theorem Floe.tiny (R : Floe P J) (H : Harbor.{u} P h C) (ht : t ∈ Ioc 0 h)
    (hf : Filled P c f) (ha : ∀ i j, dist (a i) (a j) ≤ D)
    (hc : ∀ i, dist (a i) (c i) ≤ V) (b : ι → X)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s ∈ Ioc (0:ℝ) 1,
      (J (slide a b s) - collarPotential P f t (slide a b s)) - (J a - collarPotential P f t a) <
        s * (2 * Real.pi * (V/t + C*D*t) * (∑' i, dist (a i) (b i)) + ε) := by
  let := Fintype.ofFinite ι
  let g := SurfaceEnergy.fill P a
  have hg : Filled P a g := H.legal.filled _
  obtain ⟨s,hs,lt⟩ := R.shift hg b he
  refine ⟨s,hs,?_⟩
  let E := V/t + C*D*t
  have hd (i : ι) (z : Circle) :
      dist (scale t⁻¹ (log (a i) (f ((P i).read t z)))) (normal g (P i) (a i) z) ≤ E := by
    refine (dist_triangle _ (scale t⁻¹ (log (a i) (g ((P i).read t z)))) _).trans
      (add_le_add ?_ ?_)
    · rw [dist_scale _ _ (inv_nonneg.mpr ht.1.le), inv_mul_eq_div]
      apply div_le_div_of_nonneg_right _ ht.1.le
      exact (dist_log_le ..).trans ((dist_comm ..).le.trans
        (hg.dist_le H.legal hf hc _ ((H.width i).read_bay ht.2 z)))
    · exact (dist_comm ..).le.trans (H.calm.normal_error H.wide hg ha i ht z)
  have lower :
      s * ((-(∑' i, flux g (P i) (a i) (b i))) -
          2 * Real.pi * E * (∑' i, dist (a i) (b i))) ≤
        collarPotential P f t (slide a b s) - collarPotential P f t a := by
    rw [collarPotential_diff]
    simp only [tsum_fintype]
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have k := (hg.land H.legal i).tangentEstimate ht.1
      (hf.continuous.comp ((H.width i).continuous_rim ht.2)) (hd i) (b i) (step s)
    rw [coe_step (Ioc_subset_Icc_self hs)] at k
    exact k
  unfold E at lower
  linear_combination lt + lower

theorem Floe.along (R : Floe P J) (H : Harbor.{u} P h C) (ht : t ∈ Ioc 0 h)
    (hf : Filled P c f)
    (ha : ∀ i j, dist (a i) (a j) ≤ D) (hb : ∀ i j, dist (b i) (b j) ≤ D)
    (hac : ∀ i, dist (a i) (c i) ≤ V) (hbc : ∀ i, dist (b i) (c i) ≤ V) :
    (J b - collarPotential P f t b) - (J a - collarPotential P f t a) ≤
      2 * Real.pi * (V/t + C*D*t) * (∑' i, dist (a i) (b i)) := by
  let F := fun x => J (slide a b x) - collarPotential P f t (slide a b x)
  rw [show J b - collarPotential P f t b = F 1 by simp [F],
    show J a - collarPotential P f t a = F 0 by simp [F]]
  refine unlock _ _ ((R.cont a b).sub
    (collarPotential_cont (fun i => hf.continuous.comp ((H.width i).continuous_rim ht.2))
      a b).continuousOn) ?_
  intro x hx ε he
  obtain ⟨s,hs,lt⟩ := R.tiny H ht hf (slide_diameter ha hb x) (V := V)
    (by
      intro i
      have h := dist_chord_le (a i) (b i) (c i) (c i) (step x)
      rw [chord_same] at h
      exact h.trans ((add_le_add
        (mul_le_mul_of_nonneg_left (hac i) (sub_nonneg.mpr (step x).prop.2))
        (mul_le_mul_of_nonneg_left (hbc i) (step x).prop.1)).trans_eq (by ring)))
    b he
  refine ⟨s,hs,?_⟩
  have d (i) : dist (slide a b x i) (b i) = (1-x) * dist (a i) (b i) := by
    rw [slide,dist_chord_right,coe_step (Ico_subset_Icc_self hx)]
  simp_rw [d, tsum_mul_left, mul_left_comm _ (1-x)] at lt
  unfold F
  rw [show x + (1-x)*s = (1-s)*x+s*1 by ring,
    slide_affine a b (Ico_subset_Icc_self hx) (right_mem_Icc.mpr zero_le_one)
      (Ioc_subset_Icc_self hs),
    slide_one]
  exact lt

/-- Uniform finite control of cost by squared distances to frozen points.
Strict bounds to ease ultralimits. -/
def Frozen (P : ι → Port S) (J : (ι → X) → ℝ) (h C : ℝ) : Prop :=
  ∀ (a b : ι → X) (D V : ℝ) (_ : ∀ i j, dist (a i) (a j) < D)
    (_ : ∀ i j, dist (b i) (b j) < D) (_ : ∀ i, dist (a i) (b i) < V)
    (f : S → X) (_ : Filled P a f), ∀ t ∈ Ioc 0 h,
    |(J b - J a) - (collarPotential P f t b - collarPotential P f t a)| ≤
      2 * Real.pi * (V/t + C*D*t) * (∑' i, dist (a i) (b i))

theorem Floe.frozen (R : Floe P J) (H : Harbor.{u} P h C) :
    Frozen P J h C := by
  intro a b D V ha hb hab f hf t ht
  rw [sub_sub_sub_comm]
  have a' := fun i j => (ha i j).le
  have b' := fun i j => (hb i j).le
  have ba := fun i => (dist_comm ..).le.trans (hab i).le
  have aa (i) : dist (a i) (a i) ≤ V := by rw [dist_self]; exact dist_nonneg.trans (hab i).le
  refine abs_sub_le_iff.mpr ⟨R.along H ht hf a' b' aa ba, ?_⟩
  simpa [dist_comm] using R.along H ht hf b' a' ba aa

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
