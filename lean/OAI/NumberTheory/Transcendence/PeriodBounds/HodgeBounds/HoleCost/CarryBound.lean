module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LocalVariation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.MetricDifferential
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.LogAnnuli

/-!
# Small weighted angle cutoffs

Towards the locally Lipschitz field upper bound at L7964 (*p-adic Schanuel*).
For `spatial`: Band + Echo surgery, energy localization as in
Echo (`tally_diff`). For `charge`: the spatial cutoff can ensure
weighted energy small for bounded fields. Combine with radial
truncation, paying also an *unweighted radial* energy tail on
high values (stopping the field when far enough from a fixed center).

Re-export Refrain and Echo for downstream use.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Pour

open Set Filter Metric MeasureTheory SurfaceEnergy FieldRecovery
open scoped ENNReal Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    [MeshCosts.Wash.{0}]

lemma resonance_power [MeshCosts.CuspComparison.{0}]
    {F G : S → ℝ} (hF : Lip F) (hG : Lip G) {K : Set S} (mK : MeasurableSet K)
    (e : ∀ z ∈ K, G =ᶠ[𝓝 z] F) :
    (power G).restrict K = (power F).restrict K := by
  simpa only [blank_bill] using resonance_bill blank_local hF hG mK e

variable [CompactSpace S]

section Spatial

open WeakCalculus

private lemma addPoint [MeshCosts.CuspComparison.{0}]
    {K : Set S} (hK : IsClosed K) {x} (hx : x ∉ K)
    {F : S → ℝ} (hF : Lip F) (hf : F =ᶠ[𝓝 x] 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : S → ℝ, Lip G ∧ G =ᶠ[𝓝 x] 1 ∧ (∀ y ∈ K, G =ᶠ[𝓝 y] F) ∧
      (power G).real univ ≤ ε + (power F).real univ := by
  obtain ⟨t,z,hz,rfl⟩ : ∃ (t : Tile S) (z : ℂ), z ∈ t.source ∧ t z = x :=
    ⟨_, (Tile.here x).surjOn (Tile.mem_here x)⟩
  obtain ⟨r,hr,disk⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (t.open_source.mem_nhds hz)
      ((t.continuousAt hz) (inter_mem (hK.isOpen_compl.mem_nhds hx)
        (hf.eventuallyEq_nhds))))
  let D := closedBall z r
  have cD : IsCompact D := isCompact_closedBall _ _
  have sub : D ⊆ t.source := disk.trans inter_subset_left
  have resF : AgreesOnChart t D 0 F :=
    fun _ hw => ((disk hw).2.2 : F =ᶠ[_] _).comp_tendsto (t.continuousAt (sub hw))
  obtain ⟨C,hC,bump⟩ := cutoff_log
  obtain ⟨a,ha,hε'⟩ : ∃ a < Real.log r, C / (Real.log r - a) ≤ ε :=
    ⟨Real.log r - C / ε, sub_lt_self _ (by positivity), by
      rw [sub_sub_cancel, div_div_eq_mul_div, mul_div_cancel_left₀ _ hC.ne']⟩
  obtain ⟨f,diff,rad,energy⟩ := bump ha z
  obtain ⟨G,hG,out,resG⟩ := stitch isOpen_univ cD (subset_univ _) sub
    ((diff.of_le (by simp)).locallyLipschitz.locallyLipschitzOn)
    (fun w hw => rad.high (by
      rw [Real.exp_log hr]
      exact (not_le.mp (mt mem_closedBall.mpr hw.2)).le))
    hF resF
  have cl := (cD.image_of_continuousOn (t.continuousOn.mono sub)).isClosed
  have outside : ∀ y ∈ (t '' D)ᶜ, G =ᶠ[𝓝 y] F :=
    fun _ hy => out.eventuallyEq_of_mem (cl.isOpen_compl.mem_nhds hy)
  refine ⟨G,hG,?_,fun y hy => outside _ ?_,?_⟩
  · rw [← t.map_nhds_eq hz]
    exact (resG z (mem_closedBall_self hr.le)).trans
      (rad.inner (by rw [dist_self]; positivity))
  · rintro ⟨w,hw,rfl⟩
    exact (disk hw).2.1 hy
  have := (power_spec hG).2
  have := (power_spec hF).2
  rw [← measureReal_add_measureReal_compl cl.measurableSet]
  apply add_le_add
  · have e := resG.real_image blank_local cD.measurableSet sub hG
    rw [blank_bill, blank_cost] at e
    have act w : dirichlet 1 f w = ink f w / 2 :=
      dirichlet_real_one (diff.differentiable (by simp) w)
    simp_rw [e,act, integral_div]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact (half_le_self (inkpot_nonneg f)).trans (energy.trans hε')
    intro w hw
    have hs : tsupport f ⊆ D := by simpa [Real.exp_log hr] using rad.support
    rw [ink, fderiv_of_notMem_tsupport ℝ (fun h => hw (hs h))]
    simp
  · rw [Measure.real, ← Measure.restrict_apply_self,
      resonance_power hF hG cl.measurableSet.compl outside, Measure.restrict_apply_self]
    exact measureReal_mono (subset_univ _)

omit [CompactSpace S] in
private lemma power_null :
    power (0 : S → ℝ) = 0 := by
  refine (power_tints (Lip.frozen 0)).unique ?_
    (Homeomorph.refl _).isLocalHomeomorph Function.surjective_id
  intro c s _ _ _
  unfold powerDye
  change (0 : Measure S) _ = ∫⁻ z in s, ENNReal.ofReal (dirichlet 1 (fun _ => 0) z)
  simp [dirichlet_const]

theorem spatial [MeshCosts.CuspComparison.{0}] {P K : Set S}
    (hP : P.Finite) (hK : IsClosed K) (h : Disjoint K P) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : S → ℝ, Lip w ∧ (∀ x ∈ K, w =ᶠ[𝓝 x] 0) ∧ (∀ x ∈ P, w =ᶠ[𝓝 x] 1) ∧
      (power w).real univ ≤ ε := by
  induction P, hP using Set.Finite.induction_on generalizing K ε with
  | empty =>
    exact ⟨0, Lip.frozen 0, fun _ _ => .rfl, fun _ => False.elim,
      by simpa [power_null] using hε.le⟩
  | @insert x P hx hP ih =>
    obtain ⟨F,hF,f0,f1,ec⟩ := ih (K := insert x K)
      (isClosed_singleton.union hK)
      (by rw [disjoint_insert_left]; exact ⟨hx,h.mono_right (subset_insert _ _)⟩)
      (half_pos hε)
    rw [disjoint_insert_right] at h
    obtain ⟨G,hG,gx,e,en⟩ := addPoint (hK.union hP.isClosed)
      (not_or.mpr ⟨h.1,hx⟩) hF (f0 x (mem_insert _ _)) (half_pos hε)
    refine ⟨G,hG,fun y hy => (e y (.inl hy)).trans (f0 y (.inr hy)), ?_,
      en.trans (by linarith)⟩
    rintro y (rfl | hy)
    · exact gx
    · exact (e y (.inr hy)).trans (f1 y hy)

end Spatial

section Angle

omit [MeshCosts.Wash]

open scoped Real

/-- Angle used to swap fields. `w` spatial cutoff equal to 1 near punctures;
`d` distance between fields. -/
def bend (R w d : ℝ) : ℝ :=
  max 0 (min (π/2) (min (2-2*w) (4-R⁻¹*d)))

lemma bend_off (R d : ℝ) : bend R 1 d = 0 := by
  rw [bend, max_eq_left]
  exact (min_le_right ..).trans ((min_le_left ..).trans (by norm_num))

lemma bend_on {R d : ℝ} (hr : 0 < R) (hd : d ≤ R) : bend R 0 d = π/2 := by
  have h : R⁻¹*d ≤ 1 := (inv_mul_le_iff₀ hr).mpr (by simpa using hd)
  rw [bend, min_eq_left, max_eq_right (by positivity)]
  exact le_min (by linarith [Real.pi_le_four]) (by linarith [Real.pi_le_four])

lemma bend_local (R : ℝ) : LocallyLipschitz (fun p : ℝ × ℝ => bend R p.1 p.2) :=
  ((LipschitzWith.const _).max ((LipschitzWith.const _).min
    (((LipschitzWith.const _).sub
        ((lipschitzWith_smul (2 : ℝ)).comp LipschitzWith.prod_fst)).min
      ((LipschitzWith.const _).sub
        ((lipschitzWith_smul R⁻¹).comp LipschitzWith.prod_snd))))).locallyLipschitz

private lemma touch {f g : ℂ → ℝ} {a b : ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (he : f z = b - a * g z)
    (le : ∀ᶠ x in 𝓝 z, f x ≤ b - a * g x) :
    dirichlet 1 f z = a^2 * dirichlet 1 g z := by
  have h : IsLocalMax (fun x => f x + a * g x) z :=
    le.mono fun x hx => show f x + a * g x ≤ _ from by linarith
  have e := h.hasFDerivAt_eq_zero (hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul a))
  rw [dirichlet_real_one hf, dirichlet_real_one hg, eq_neg_of_add_eq_zero_left e,
      norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_div_assoc]

private lemma point {R : ℝ} (hr : 0 < R)
    {w d θ : ℂ → ℝ} {z : ℂ}
    (eqn : ∀ x, θ x = bend R (w x) (d x))
    (hw : DifferentiableAt ℝ w z) (hd : DifferentiableAt ℝ d z)
    (ht : DifferentiableAt ℝ θ z) (nn : 0 ≤ d z)
    {c : ℝ} (hc : 0 ≤ c) (onTail : w z ≠ 1 → R < d z → c = 32) :
    dirichlet 1 θ z * (d z ^ 2 * 2) ≤
      dirichlet 1 w z * (128 * R^2) + dirichlet 1 d z * c := by
  have wn := dirichlet_nonneg 1 w z
  have dn := dirichlet_nonneg 1 d z
  by_cases h : fderiv ℝ θ z = 0
  · rw [dirichlet_real_one ht, h, norm_zero, zero_pow (by decide), zero_div, zero_mul]
    positivity
  have pos : 0 < θ z := by
    by_contra! small
    have hmin : IsLocalMin θ z := .of_forall fun x =>
      small.trans (by rw [eqn]; exact le_max_left ..)
    exact h hmin.fderiv_eq_zero
  have lt : θ z < π/2 := by
    by_contra! big
    have hmax : IsLocalMax θ z := .of_forall fun x => le_trans (by
      rw [eqn]
      exact max_le (by positivity) (min_le_left ..)) big
    exact h hmax.fderiv_eq_zero
  have ev : ∀ᶠ x in 𝓝 z, θ x = min (2 - 2 * w x) (4 - R⁻¹ * d x) := by
    filter_upwards [ht.continuousAt.eventually (Ioo_mem_nhds pos lt)] with x hx
    have e := eqn x
    unfold bend at e
    clear * - e hx
    grind
  have depth : d z ^ 2 * 2 ≤ 32 * R ^ 2 := by
    have bd := pos.trans_le (ev.self_of_nhds.trans_le (min_le_right ..))
    have : d z ≤ R*4 := (inv_mul_le_iff₀ hr).mp (by linarith)
    nlinarith
  rcases (show θ z = _ ∨ θ z = _ from
    (min_choice _ _).imp (ev.self_of_nhds.trans ·) (ev.self_of_nhds.trans ·)) with atW | atD
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [touch ht hw atW (ev.mono fun x e => e.trans_le (min_le_left ..))]
    exact (mul_le_mul_of_nonneg_left depth (by positivity)).trans_eq (by ring)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have ne : w z ≠ 1 := by
      intro e
      rw [eqn, e, bend_off] at pos
      exact lt_irrefl _ pos
    have tall : R < d z := by
      simpa using (lt_inv_mul_iff₀ hr).mp
        (show 1 < R⁻¹ * d z by linarith [Real.pi_le_four])
    rw [onTail ne tall, touch ht hd atD (ev.mono fun x e => e.trans_le (min_le_right ..))]
    exact (mul_le_mul_of_nonneg_left depth (by positivity)).trans_eq (by field_simp)

end Angle

theorem charge {R : ℝ} (hr : 0 < R)
    {w d θ : S → ℝ} (hw : Lip w) (hd : Lip d) (nn : ∀ x, 0 ≤ d x)
    (eqn : ∀ x, θ x = bend R (w x) (d x))
    {T : Set S} (mt : MeasurableSet T) (tail : ∀ x, w x ≠ 1 → R < d x → x ∈ T) :
    Lip θ ∧
    ∫ x, d x ^ 2 * 2 ∂power θ ≤
      (128 * R^2) * (power w).real univ + 32 * (power d).real T := by
  have ht : Lip θ := by
    rw [funext eqn]
    exact (hw.pairWith hd).thenLocal (bend_local R)
  refine ⟨ht,?_⟩
  -- As in Refrain (twist_power)
  have hp : IsLocalHomeomorph (id : S → S) := (Homeomorph.refl _).isLocalHomeomorph
  have tw := (power_tints hw).withDensity hp (power_meas hw)
    (aemeasurable_const (b := ENNReal.ofReal (128 * R^2)))
  have td := (power_tints hd).withDensity hp (power_meas hd)
    ((aemeasurable_const (b := ENNReal.ofReal 32)).indicator mt)
  have tt := (power_tints ht).withDensity hp (power_meas ht)
    (weighted_power hd ht 2).aemeasurable.ennreal_ofReal
  have charge :
      (power θ).withDensity (fun x => ENNReal.ofReal (d x ^ 2 * 2)) ≤
      (power w).withDensity (fun _ => ENNReal.ofReal (128 * R^2)) +
        (power d).withDensity (T.indicator (fun _ => ENNReal.ofReal 32)) := by
    apply measure_le_patches (X := ℂ)
    intro x
    obtain ⟨c,hx⟩ : ∃ c : Tile S, x ∈ c.target := ⟨_, Tile.mem_here x⟩
    refine ⟨c.toOpenPartialHomeomorph, hx, fun s ms sub => ?_⟩
    have inj : InjOn (id ∘ c) s := c.injOn.mono sub
    rw [Measure.add_apply, ← Function.id_comp (⇑c.toOpenPartialHomeomorph),
      tt c ms sub inj, tw c ms sub inj, td c ms sub inj,
      ← lintegral_add_left']
    case hf =>
      exact ((power_meas hw c).mono_measure (Measure.restrict_mono sub le_rfl)).mul aemeasurable_const
    apply lintegral_mono_ae
    apply ae_restrict_of_ae_restrict_of_subset sub
    have hi : c.source =ᵐ[volume] interior c.source := by rw [c.open_source.interior_eq]
    filter_upwards [MetricVelocity.ae_differentiableAt hi (hw c), MetricVelocity.ae_differentiableAt hi (hd c),
      MetricVelocity.ae_differentiableAt hi (ht c)] with z wz dz tz
    let b := T.indicator (fun _ => (32 : ℝ)) (c z)
    have hb : 0 ≤ b := indicator_nonneg (fun _ _ => by norm_num) _
    have eq : ENNReal.ofReal b = T.indicator (fun _ => ENNReal.ofReal 32) (id (c z)) := by
      simp only [id_eq, b, indicator]
      split <;> simp
    simp only [powerDye]
    rw [← eq, ← ENNReal.ofReal_mul (dirichlet_nonneg ..),
      ← ENNReal.ofReal_mul (dirichlet_nonneg ..), ← ENNReal.ofReal_mul (dirichlet_nonneg ..),
      ← ENNReal.ofReal_add (mul_nonneg (dirichlet_nonneg ..) (by positivity))
        (mul_nonneg (dirichlet_nonneg ..) hb)]
    exact ENNReal.ofReal_le_ofReal (point hr (fun x => eqn (c x)) wz dz tz (nn _) hb
      (fun ne tall => indicator_of_mem (tail _ ne tall) _))
  have := (power_spec hw).2
  have := (power_spec hd).2
  have bound := charge univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    withDensity_indicator mt, withDensity_const, withDensity_const, Measure.add_apply,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, Measure.restrict_apply_univ] at bound
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (weighted_power hd ht 2)
      (.of_forall fun x => show 0 ≤ d x ^ 2 * 2 by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (show 0 ≤ (32:ℝ) by norm_num),
    ofReal_measureReal, ofReal_measureReal]
  exact bound

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Pour
