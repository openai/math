module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DifferentialRules
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PlaneOperators
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.NumberTheory.Transcendence.Arcs.Surface.Riemann

-- For det_of_hasDeriv

/-!
# Pointwise energy rules

Dirichlet and Jacobian densities. In particular they are pointwise
(not just a.e.) natural under changes of chart and distance-preserving
postcomposition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open Set MeasureTheory Filter
open scoped Topology NNReal

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {f : ℂ → X} {k : ℂ → Y} {q : Op} {z : ℂ} {g g' : ℂ → Op}

theorem qField_pos (f : ℂ → X) (z : ℂ) : (qField f z).IsPositive := by
  unfold qField
  split
  · rename_i h
    exact h.choose_spec.1
  · exact ContinuousLinearMap.isPositive_zero

theorem qField_cases (f : ℂ → X) (z : ℂ) :
    qField f z = 0 ∨ HasQAt f (quad (qField f z)) z := by
  unfold qField
  split
  · rename_i h
    exact .inr h.choose_spec.2
  · exact .inl rfl

theorem HasQAt.qField_eq (h : HasQAt f (quad q) z) (hq : q.IsPositive) :
    qField f z = q := by
  have hex : ∃ p : Op, p.IsPositive ∧ HasQAt f (quad p) z := ⟨q,hq,h⟩
  rw [qField, dite_eq_left hex]
  exact Op.ext hex.choose_spec.1.isSymmetric hq.isSymmetric (congrFun (hex.choose_spec.2.unique h))

theorem HasQAt.hasQAt_qField (h : HasQAt f (quad q) z) (hq : q.IsPositive) :
    HasQAt f (quad (qField f z)) z := by rwa [h.qField_eq hq]

private theorem transfer {w : ℂ} (A : Op → Op)
    (hA : ∀ ⦃q : Op⦄, q.IsPositive → HasQAt f (quad q) z →
      (A q).IsPositive ∧ HasQAt k (quad (A q)) w)
    (hA0 : A 0 = 0)
    (hb : ∀ ⦃q : Op⦄, q.IsPositive → HasQAt k (quad q) w →
      ∃ p : Op, p.IsPositive ∧ HasQAt f (quad p) z) :
    qField k w = A (qField f z) := by
  by_cases hf : ∃ q : Op, q.IsPositive ∧ HasQAt f (quad q) z
  · obtain ⟨q,hq,h⟩ := hf
    rw [h.qField_eq hq]
    obtain ⟨hp,he⟩ := hA hq h
    exact he.qField_eq hp
  · have hk : ¬∃ q : Op, q.IsPositive ∧ HasQAt k (quad q) w :=
      fun ⟨_, hp, he⟩ => hf (hb hp he)
    rw [qField, dite_eq_right hk, qField, dite_eq_right hf, hA0]

private theorem hasQAt_scale (h : HasQAt k (quad q) z) {c : ℝ}
    (hs : ∀ᶠ a in 𝓝 (z,z), dist (f a.1) (f a.2) = c * dist (k a.1) (k a.2)) :
    HasQAt f (quad (c ^ 2 • q)) z :=
  (h.scale hs).congr_q fun _ => (quad_smul _ _ _).symm

theorem qField_scale {c : ℝ}
    (hs : ∀ᶠ a in 𝓝 (z,z), dist (f a.1) (f a.2) = c * dist (k a.1) (k a.2)) :
    qField f z = c ^ 2 • qField k z := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul] at hs
    have h := (HasMDAt.of_dist_zero hs).hasQAt
    rw [zero_pow (by decide), zero_smul ℝ (qField k z)]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact (h.congr_q (fun u => (quad_zero u).symm)).qField_eq ContinuousLinearMap.isPositive_zero
  refine transfer (fun q => c ^ 2 • q)
    (fun _ hq h => ⟨hq.smul_of_nonneg (sq_nonneg _), hasQAt_scale h hs⟩)
    (smul_zero (A := Op) (c ^ 2)) ?_
  intro q hq h
  exact ⟨c⁻¹ ^ 2 • q, hq.smul_of_nonneg (sq_nonneg _),
    hasQAt_scale h (hs.mono fun _ he => by rw [he, inv_mul_cancel_left₀ hc])⟩

theorem qField_congr_dist
    (hs : ∀ᶠ a in 𝓝 (z,z), dist (f a.1) (f a.2) = dist (k a.1) (k a.2)) :
    qField f z = qField k z := by
  have h := qField_scale (f := f) (k := k) (z := z) (c := 1) (by simpa only [one_mul] using hs)
  rwa [one_pow, one_smul ℝ (qField k z)] at h

theorem qField_isometry_comp {φ : X → Y} (hφ : Isometry φ) :
    qField (φ ∘ f) z = qField f z :=
  qField_congr_dist (.of_forall fun _ => hφ.dist_eq _ _)

theorem qField_congr {f' : ℂ → X} (hf : f =ᶠ[𝓝 z] f') : qField f z = qField f' z := by
  apply qField_congr_dist
  rw [nhds_prod_eq]
  filter_upwards [hf.prod_mk hf] with a ha
  rw [ha.1, ha.2]

variable {e : ℂ → ℂ} {d : Op}

theorem HasQAt.comp_quad (h : HasQAt f (quad q) (e z)) (he : HasFDerivAt e d z) :
    HasQAt (f ∘ e) (quad (d.adjoint * q * d)) z :=
  (h.comp_hasFDerivAt he).congr_q fun v => (quad_comp q d v).symm

theorem qField_comp_of_hasStrictFDerivAt (he : HasStrictFDerivAt e d z) (hd : d.det ≠ 0) :
    qField (f ∘ e) z = d.adjoint * qField f (e z) * d := by
  refine transfer (fun q => d.adjoint * q * d)
    (fun _ hq h => ⟨Op.isPositive_conj hq d, h.comp_quad he.hasFDerivAt⟩)
    (by rw [mul_zero, zero_mul]) ?_
  intro q hq h
  obtain ⟨e', rfl⟩ := Op.isInvertible hd
  let i := he.localInverse e e' z
  have H : HasQAt (f ∘ e) (quad q) (i (e z)) := by
    simpa only [i, he.localInverse_apply_image]
  refine ⟨_, Op.isPositive_conj hq e'.symm,
    (H.comp_quad he.to_localInverse.hasFDerivAt).congr ?_⟩
  exact he.eventually_right_inverse.mono fun y hy => congrArg f hy.symm

theorem qField_comp (he : ContDiffAt ℝ 1 e z) (hd : (fderiv ℝ e z).det ≠ 0) :
    qField (f ∘ e) z = (fderiv ℝ e z).adjoint * qField f (e z) * fderiv ℝ e z :=
  qField_comp_of_hasStrictFDerivAt (he.hasStrictFDerivAt one_ne_zero) hd

theorem qField_norm_le {C : ℝ}
    (hf : ∀ᶠ y in 𝓝 z, dist (f y) (f z) ≤ C * dist y z) :
    ‖qField f z‖ ≤ C ^ 2 := by
  rcases qField_cases f z with h|h
  · rw [h, norm_zero]
    exact sq_nonneg C
  · exact Op.norm_le_of_quad_le (qField_pos f z) (sq_nonneg _) (h.bound hf)

theorem qField_lipschitz_bound {s : Set ℂ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f s) (hz : s ∈ 𝓝 z) :
    ‖qField f z‖ ≤ (C : ℝ) ^ 2 :=
  qField_norm_le (mem_of_superset hz fun _ hy => hf.dist_le_mul _ hy _ (mem_of_mem_nhds hz))

theorem qField_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u : ℂ → F} {l : ℂ →L[ℝ] F}
    (hu : HasFDerivAt u l z) :
    qField u z = l.adjoint.comp l :=
  ((HasMDAt.of_hasFDerivAt hu).hasQAt.congr_q fun v => (quad_adjoint_comp_self l v).symm).qField_eq
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

/-! ## Density rules -/

theorem dirichlet_nonneg (g : ℂ → Op) (f : ℂ → X) (z : ℂ) :
    0 ≤ dirichlet g f z :=
  dens_nonneg _ (qField_pos f z)

theorem mapJac_nonneg (f : ℂ → X) (z : ℂ) :
    0 ≤ mapJac f z :=
  Real.sqrt_nonneg _

theorem mapJac_le_dirichlet (hg : (g z).det ≠ 0) :
    mapJac f z ≤ dirichlet g f z :=
  sqrt_det_le_dens hg (qField_pos f z)

theorem mapJac_le_dirichlet_one (f : ℂ → X) (z : ℂ) :
    mapJac f z ≤ dirichlet 1 f z :=
  mapJac_le_dirichlet (by simp [Op.det_one])

theorem dirichlet_scale {c : ℝ}
    (hs : ∀ᶠ a in 𝓝 (z,z), dist (f a.1) (f a.2) = c * dist (k a.1) (k a.2)) :
    dirichlet g f z = c ^ 2 * dirichlet g k z := by
  rw [dirichlet, qField_scale hs, dens_smul, dirichlet]

theorem mapJac_scale {c : ℝ}
    (hs : ∀ᶠ a in 𝓝 (z,z), dist (f a.1) (f a.2) = c * dist (k a.1) (k a.2)) :
    mapJac f z = c ^ 2 * mapJac k z := by
  rw [mapJac, qField_scale hs, Op.sqrt_det_smul _ (sq_nonneg _), mapJac]

theorem dirichlet_congr {f' : ℂ → X} (hg : g z = g' z) (hf : f =ᶠ[𝓝 z] f') :
    dirichlet g f z = dirichlet g' f' z := by
  rw [dirichlet, dirichlet, hg, qField_congr hf]

theorem mapJac_congr {f' : ℂ → X} (hf : f =ᶠ[𝓝 z] f') :
    mapJac f z = mapJac f' z := by
  rw [mapJac, mapJac, qField_congr hf]

theorem dirichlet_congr_dist
    (hs : ∀ᶠ a in 𝓝 (z,z), dist (f a.1) (f a.2) = dist (k a.1) (k a.2)) :
    dirichlet g f z = dirichlet g k z := by
  rw [dirichlet, dirichlet, qField_congr_dist hs]

theorem mapJac_congr_dist
    (hs : ∀ᶠ a in 𝓝 (z,z), dist (f a.1) (f a.2) = dist (k a.1) (k a.2)) :
    mapJac f z = mapJac k z := by
  rw [mapJac, mapJac, qField_congr_dist hs]

theorem dirichlet_isometry_comp {φ : X → Y} (hφ : Isometry φ) :
    dirichlet g (φ ∘ f) z = dirichlet g f z := by
  rw [dirichlet, dirichlet, qField_isometry_comp hφ]

theorem mapJac_isometry_comp {φ : X → Y} (hφ : Isometry φ) :
    mapJac (φ ∘ f) z = mapJac f z := by
  rw [mapJac, mapJac, qField_isometry_comp hφ]

theorem dirichlet_comp (he : ContDiffAt ℝ 1 e z) (hd : (fderiv ℝ e z).det ≠ 0)
    {a : ℝ} (ha : 0 < a) (hs : ∀ v, ‖g' (e z) (fderiv ℝ e z v)‖ = a * ‖g z v‖) :
    dirichlet g (f ∘ e) z = dirichlet g' f (e z) * |(fderiv ℝ e z).det| := by
  rw [dirichlet, dirichlet, qField_comp he hd]
  exact dens_comp _ ha hs

theorem mapJac_comp (he : ContDiffAt ℝ 1 e z) (hd : (fderiv ℝ e z).det ≠ 0) :
    mapJac (f ∘ e) z = mapJac f (e z) * |(fderiv ℝ e z).det| := by
  rw [mapJac, mapJac, qField_comp he hd, Op.sqrt_det_conj]

theorem dirichlet_comp_one (he : AnalyticAt ℂ e z) (hd : deriv e z ≠ 0) :
    dirichlet 1 (f ∘ e) z = dirichlet 1 f (e z) * ‖deriv e z‖ ^ 2 := by
  have he' : ContDiffAt ℝ 1 e z := he.restrictScalars.contDiffAt
  have h := he.differentiableAt.hasDerivAt
  have hdet := Arcs.Surface.det_of_hasDeriv h
  rw [← abs_sq, ← hdet]
  refine dirichlet_comp he' (by rw [hdet]; positivity) (norm_pos_iff.mpr hd) fun v => ?_
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (norm_mul v _).trans (mul_comm _ _)

theorem mapJac_comp_analytic (he : AnalyticAt ℂ e z) (hd : deriv e z ≠ 0) :
    mapJac (f ∘ e) z = mapJac f (e z) * ‖deriv e z‖ ^ 2 := by
  have hdet := Arcs.Surface.det_of_hasDeriv he.differentiableAt.hasDerivAt
  rw [← abs_sq, ← hdet]
  exact mapJac_comp he.restrictScalars.contDiffAt (by rw [hdet]; positivity)

theorem dirichlet_real {u : ℂ → ℝ} (hu : DifferentiableAt ℝ u z) :
    dirichlet g u z = ‖(fderiv ℝ u z).comp (g z).inverse‖ ^ 2 / 2 * |(g z).det| := by
  rw [dirichlet, qField_of_hasFDerivAt hu.hasFDerivAt, dens_real]

theorem dirichlet_real_one {u : ℂ → ℝ} (hu : DifferentiableAt ℝ u z) :
    dirichlet 1 u z = ‖fderiv ℝ u z‖ ^ 2 / 2 := by
  rw [dirichlet_real hu, Pi.one_apply, Op.inverse_one, Op.det_one, abs_one, mul_one]
  rfl

theorem mapJac_real {u : ℂ → ℝ} (hu : DifferentiableAt ℝ u z) :
    mapJac u z = 0 := by
  rw [mapJac, qField_of_hasFDerivAt hu.hasFDerivAt, det_real, Real.sqrt_zero]

theorem qField_const (c : X) (z : ℂ) : qField (fun _ => c) z = 0 := by
  have h := (HasMDAt.const z c).hasQAt
  exact (h.congr_q (fun v => by rw [quad_zero]; norm_num)).qField_eq
    ContinuousLinearMap.isPositive_zero

theorem dirichlet_const (g : ℂ → Op) (c : X) (z : ℂ) :
    dirichlet g (fun _ => c) z = 0 := by
  rw [dirichlet, qField_const, dens_zero]

theorem mapJac_const (c : X) (z : ℂ) :
    mapJac (fun _ => c) z = 0 := by
  rw [mapJac, qField_const, Op.det_zero, Real.sqrt_zero]

theorem mapJac_zero (f : ℂ → X) (z v : ℂ) (hv : v ≠ 0)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, f (z + r • v) = f z) :
    mapJac f z = 0 := by
  rw [mapJac, Op.det_eq_zero (qField_pos f z) hv, Real.sqrt_zero]
  rcases qField_cases f z with he|he
  · rw [he, quad_zero]
  · refine tendsto_nhds_unique (he.speed_sq v) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h] with r hr
    rw [hr, dist_self, zero_div, zero_pow (by decide)]

theorem dirichlet_le (g : ℂ → Op) (f : ℂ → X) (z : ℂ) :
    dirichlet g f z ≤ ‖qField f z‖ * (‖g z‖ ^ 2 / |(g z).det|) :=
  dens_le _ _

theorem dirichlet_lipschitz_bound {s : Set ℂ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f s) (hz : s ∈ 𝓝 z) :
    dirichlet g f z ≤ (C : ℝ) ^ 2 * (‖g z‖ ^ 2 / |(g z).det|) :=
  (dirichlet_le _ _ _).trans
    (mul_le_mul_of_nonneg_right (qField_lipschitz_bound hf hz) (by positivity))

theorem dirichlet_one_lipschitz_bound {s : Set ℂ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f s) (hz : s ∈ 𝓝 z) :
    dirichlet 1 f z ≤ (C : ℝ) ^ 2 :=
  (dens_one_le _).trans (qField_lipschitz_bound hf hz)

theorem mapJac_lipschitz_bound {s : Set ℂ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f s) (hz : s ∈ 𝓝 z) :
    mapJac f z ≤ (C : ℝ) ^ 2 :=
  (mapJac_le_dirichlet_one _ _).trans (dirichlet_one_lipschitz_bound hf hz)

/-- Monotonicity under a local distance inequality, assuming
existence of a quadratic metric differential only for the majorant. -/
theorem dirichlet_mono (hk : HasQAt k (quad (qField k z)) z)
    (hs : ∀ᶠ y in 𝓝 z, dist (f y) (f z) ≤ dist (k y) (k z)) :
    dirichlet g f z ≤ dirichlet g k z := by
  rcases qField_cases f z with h|h
  · rw [dirichlet, h, dens_zero]
    exact dirichlet_nonneg _ _ _
  · exact dens_mono _ (h.le hk hs)

/-! ## Integrals

In statements not assuming integrability, the real-valued integral
still follows Mathlib convention (0 when non-integrable).
-/

theorem energy_nonneg (g : ℂ → Op) (f : ℂ → X) (s : Set ℂ) :
    0 ≤ energy g f s :=
  integral_nonneg (dirichlet_nonneg _ _)

theorem mapArea_nonneg (f : ℂ → X) (s : Set ℂ) :
    0 ≤ mapArea f s :=
  integral_nonneg (mapJac_nonneg _)

theorem energy_isometry_comp {s : Set ℂ} {φ : X → Y} (hφ : Isometry φ) :
    energy g (φ ∘ f) s = energy g f s :=
  integral_congr_ae (.of_forall fun _ => dirichlet_isometry_comp hφ)

theorem mapArea_isometry_comp {s : Set ℂ} {φ : X → Y} (hφ : Isometry φ) :
    mapArea (φ ∘ f) s = mapArea f s :=
  integral_congr_ae (.of_forall fun _ => mapJac_isometry_comp hφ)

theorem ae_qField_congr_dist {s : Set ℂ} (hs : s =ᵐ[volume] interior s)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist (k x) (k y)) :
    qField f =ᵐ[volume.restrict s] qField k := by
  rw [Measure.restrict_congr_set hs]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
  apply qField_congr_dist
  filter_upwards [prod_mem_nhds (mem_interior_iff_mem_nhds.mp hz)
    (mem_interior_iff_mem_nhds.mp hz)] with a ha
  exact h _ ha.1 _ ha.2

theorem energy_congr_dist {s : Set ℂ} (hs : s =ᵐ[volume] interior s)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist (k x) (k y)) :
    energy g f s = energy g k s :=
  integral_congr_ae ((ae_qField_congr_dist hs h).mono fun z hz => congrArg (dens (g z)) hz)

theorem mapArea_congr_dist {s : Set ℂ} (hs : s =ᵐ[volume] interior s)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist (k x) (k y)) :
    mapArea f s = mapArea k s :=
  integral_congr_ae ((ae_qField_congr_dist hs h).mono fun _ hz =>
    congrArg (fun q : Op => √q.det) hz)

theorem energy_const (g : ℂ → Op) (c : X) (s : Set ℂ) :
    energy g (fun _ => c) s = 0 := by
  simp [energy, dirichlet_const]

theorem mapArea_const (c : X) (s : Set ℂ) :
    mapArea (fun _ => c) s = 0 := by
  simp [mapArea, mapJac_const]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
