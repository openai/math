module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.WeakFields
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Cutoffs
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MeasureComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ScalarEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.DirichletPrinciple
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.GreenPairing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# WeakCalculus: wrapup + weak differentials

* `WeakFields` and `ScalarEnergyLaws` steps
* Towards `Fleck.Mark`. Collar trace treatment in later file.

Key identity: harmonic-gradient pairing tested against a weak
gradient. Compare RelativeThetaMatrix `Fine.ibp_stitch`, but now we include
a product-rule term and work directly with distributional derivatives.
Application 1, to coordinate functions: change of charts for weak
gradients. This enables both Dirichlet energy and signed densities to
be integrated coherently. We end with a localized criterion
`Beat` / `WeakOn.calm` for vanishing pairing with a harmonic gradient.
It remains to check at boundary points.

As elsewhere, see WeakCalculus notes for design/diligence/credits.
Builds especially on RelativeThetaMatrix, Fine and SurfaceMetric painting. The Laplacian
expansion trick again as in Mathlib Complex/Harmonic/Analytic.
The packing step in `Tracks.tile` / `Serene.compare` is analogous
to parts of MeshCosts and RelativeThetaMatrix (polarization, cross-mass induction).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology

open MetricMesh SurfaceMetric

theorem WeakFields.of_prerequisites : WeakFields := by
  intro ι S _ _ M g p
  constructor
  · intro hp
    refine ⟨hp.toPresents, hp.closed, hp.smooth, fun i c z hz he => ?_⟩
    have h := conform_coat hp c hz he
    obtain ⟨a,ha,eq⟩ := h.tint
    rw [eq]
    refine ⟨(hp.conform i c z hz he).1, ?_, ‖a‖, norm_pos_iff.mpr ha, fun w => ?_⟩
    · rw [det_smul, facing_det, mul_left_comm, ← mul_assoc (M.sign i)]
      exact mul_pos (by positivity) (mul_pos (mul_self_pos.mpr sign_ne)
        (hp.smooth.pos _ _ (interior_subset hz)))
    · rw [smul_apply, norm_smul, facing_norm]
  · rintro ⟨hp,hc,hg,h⟩
    refine ⟨hp,hc,hg, fun i c z hz he => ?_⟩
    obtain ⟨d,pos,a,ha,sim⟩ := h i c z hz he
    refine ⟨d, ?_⟩
    simp only [← facing_apply (M := M) (g := g)]
    refine tint_iff.mp (tint_of_similar ?_ ha (fun w => by rw [facing_norm]; apply sim))
    rw [facing_det, mul_right_comm]
    exact mul_pos pos (hg.pos _ _ (interior_subset hz))

theorem ScalarEnergyLaws.of_prerequisites : ScalarEnergyLaws where
  double hu := by
    have h := hu.paired_self
    unfold paired at h
    linarith
  pairing hp := fun hu hv h => hu.pollen hp hv h

namespace Fleck

open Complex InnerProductSpace

variable {U V K : Set ℂ} {φ f g h : ℂ → ℝ} {p q : ℂ → Dual}

/-- Integrable with integral zero. -/
@[expose] def Gaps (U : Set ℂ) (f : ℂ → ℝ) : Prop :=
  IntegrableOn f U ∧ (∫ z in U, f z) = 0

lemma Gaps.add (a : Gaps U f) (b : Gaps U g) : Gaps U (fun z => f z + g z) :=
  ⟨a.1.integrable.add b.1, by rw [integral_add a.1 b.1, a.2,b.2, add_zero]⟩

lemma Gaps.sub (a : Gaps U f) (b : Gaps U g) : Gaps U (fun z => f z - g z) :=
  ⟨a.1.integrable.sub b.1, by rw [integral_sub a.1 b.1, a.2,b.2, sub_zero]⟩

lemma Gaps.congr (a : Gaps U f) (op : IsOpen U) (h : ∀ z ∈ U, g z = f z) : Gaps U g :=
  ⟨a.1.congr_fun (fun z hz => (h z hz).symm) op.measurableSet,
   (setIntegral_congr_fun op.measurableSet h).trans a.2⟩

lemma killed (op : IsOpen U)
    (h : ∀ φ, Probe φ U → Gaps U (fun z => φ z * f z)) :
    ∀ᵐ z ∂volume.restrict U, f z = 0 := by
  rw [ae_restrict_iff' op.measurableSet]
  apply op.ae_eq_zero_of_integral_contDiff_smul_eq_zero
  · rw [locallyIntegrableOn_iff op.isLocallyClosed]
    intro K sub hk
    obtain ⟨φ,hp,-,-,e⟩ := cutoff op hk sub
    refine ((h φ hp).1.mono_set sub).congr_fun (fun z hz => ?_) hk.measurableSet
    simp [(e.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds]
  intro φ c k s
  have hp : Probe φ U := ⟨c.of_le (by simp),k,s⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
  · exact (h φ hp).2
  · intro z hz
    simp [(hp.out hz).self_of_nhds]

lemma weak_formula (hp : Probe φ U) (a : ℂ) :
    ((∫ z in U, p z a * φ z) = - ∫ z in U, f z * fderiv ℝ φ z a) ↔
    ((∫ z, p z a * φ z) = - ∫ z, f z * fderiv ℝ φ z a) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro z hz
    simp [(hp.out hz).fderiv_eq]
  · intro z hz
    simp [(hp.out hz).self_of_nhds]

lemma Weak.mono (hf : Weak U f p) (sub : V ⊆ U) : Weak V f p where
  func := hf.func.mono_set sub
  covector := hf.covector.mono_set sub
  integral φ c k s a := by
    rw [weak_formula ⟨c,k,s⟩, ← weak_formula ⟨c,k,s.trans sub⟩]
    exact hf.integral _ c k (s.trans sub) a

lemma weak_classic (op : IsOpen U) (hf : Fine f U) : Weak U f (fderiv ℝ f) :=
  ⟨hf.continuous.locallyIntegrableOn op.measurableSet, hf.rough.loc op,
    fun φ c k s a => (weak_formula ⟨c,k,s⟩ a).mpr (hf.ibp a φ c k s)⟩

-- Extending Rough.pair.
lemma weak_integrable (op : IsOpen U) (lf : LocallyIntegrableOn f U)
    (lp : LocallyIntegrableOn p U) (hf : Probe φ U) (a : ℂ) :
    IntegrableOn (fun z => p z a * φ z) U ∧
    IntegrableOn (fun z => f z * fderiv ℝ φ z a) U := by
  constructor
  · have h := (ContinuousLinearMap.apply ℝ ℝ a).locallyIntegrableOn_comp lp
    exact (integrable_of_tsupport (h.mul_continuousOn hf.c.continuous.continuousOn op.isLocallyClosed)
      hf.k.mul_left (tsupport_mul_subset_right.trans hf.sub)).integrableOn
  · have c := (hf.c.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := a))
    exact (integrable_of_tsupport (lf.mul_continuousOn c.continuousOn op.isLocallyClosed)
      (hf.k.fderiv_apply ℝ a).mul_left (tsupport_mul_subset_right.trans
        ((tsupport_fderiv_apply_subset ℝ a).trans hf.sub))).integrableOn

lemma Weak.gaps (hf : Weak U f p) (op : IsOpen U) (hp : Probe φ U) (a : ℂ) :
    Gaps U (fun z => p z a * φ z + f z * fderiv ℝ φ z a) := by
  obtain ⟨i,j⟩ := weak_integrable op hf.func hf.covector hp a
  exact ⟨i.integrable.add j, by rw [integral_add i j, hf.integral φ hp.c hp.k hp.sub, neg_add_cancel]⟩

lemma Weak.sub (hf : Weak U f p) (hg : Weak U g q) (op : IsOpen U) :
    Weak U (f-g) (p-q) := by
  refine ⟨hf.func.sub hg.func, hf.covector.sub hg.covector, fun φ c k s a => ?_⟩
  have hp : Probe φ U := ⟨c,k,s⟩
  obtain ⟨i,j⟩ := weak_integrable op hf.func hf.covector hp a
  obtain ⟨i',j'⟩ := weak_integrable op hg.func hg.covector hp a
  simp only [Pi.sub_apply, sub_apply, sub_mul]
  rw [integral_sub i i', integral_sub j j', hf.integral φ c k s, hg.integral φ c k s]
  ring

/-- Would-be divergence of φ f ∇h, with h harmonic. -/
@[expose] def spin (p : ℂ → Dual) (f h φ : ℂ → ℝ) (z : ℂ) :=
  φ z * stitch (p z) (fderiv ℝ h z) + f z * stitch (fderiv ℝ φ z) (fderiv ℝ h z)

lemma Weak.harmonic (hf : Weak U f p) (op : IsOpen U)
    (hh : HarmonicOnNhd h U) (hp : Probe φ U) :
    Gaps U (spin p f h φ) := by
  have d z (hz : z ∈ U) : ContDiffAt ℝ 1 (fderiv ℝ h) z :=
    (hh z hz).1.fderiv_right le_rfl
  have v a z (hz : z ∈ U) := (d z hz).clm_apply (contDiffAt_const (c := a))
  have L a := hf.gaps op (hp.mul op (fun z hz => (v a z hz).contDiffWithinAt)) a
  refine ((L 1).add (L I)).congr op fun z hz => ?_
  have k a : fderiv ℝ (φ * fun z => fderiv ℝ h z a) z a =
      φ z * fderiv ℝ (fderiv ℝ h) z a a + fderiv ℝ φ z a * fderiv ℝ h z a := by
    rw [fderiv_mul (hp.c.differentiable one_ne_zero z)
      ((v a z hz).differentiableAt one_ne_zero)]
    simp [fderiv_clm_apply ((d z hz).differentiableAt one_ne_zero)]
    exact mul_comm ..
  have lap := (hh z hz).2.self_of_nhds
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply] at lap
  rw [k,k]
  simp only [spin, stitch, Pi.mul_apply]
  linear_combination - f z * φ z * lap

lemma Weak.harmonic' (hf : Weak U f p) (op : IsOpen U)
    (hh : HarmonicOnNhd h U) (hc : ContDiffOn ℝ 1 φ U) (hk : IsCompact K)
    (sub : K ⊆ U) (hz : EqOn φ 0 (U \ K)) :
    Gaps U (spin p f h φ) := by
  obtain ⟨η,q,_,_,e⟩ := cutoff op hk sub
  have eq : EqOn (η * φ) φ U := by
    intro z zU
    by_cases h : z ∈ K
    · simp [(e.filter_mono (nhds_le_nhdsSet h)).self_of_nhds]
    · simp [hz (show z ∈ U \ K from ⟨zU,h⟩)]
  refine (hf.harmonic op hh (q.mul op hc)).congr op fun z zU => ?_
  rw [spin,spin, eq zU, (eq.eventuallyEq_of_mem (op.mem_nhds zU)).fderiv_eq]

section
variable {e : ℂ → ℂ} {z : ℂ}

lemma dual_norm (he : AnalyticAt ℂ e z) (hn : deriv e z ≠ 0) (A : Dual) :
    ‖A.comp (fderiv ℝ e z)‖^2 = ‖deriv e z‖^2 * ‖A‖^2 := by
  have v := dirichlet_comp_one (f := A) he hn
  have d := A.hasFDerivAt (x := e z)
  have b := d.comp z ((he.differentiableAt.restrictScalars ℝ).hasFDerivAt)
  rw [dirichlet_real_one b.differentiableAt, dirichlet_real_one d.differentiableAt,
    b.fderiv, d.fderiv] at v
  linear_combination 2 * v

lemma stitch_two (A B : Dual) : stitch A B = (‖A+B‖^2 - ‖A‖^2 - ‖B‖^2)/2 := by
  simp only [stitch, ← dual_sq, add_apply]; ring

lemma stitch_dual (he : AnalyticAt ℂ e z) (hn : deriv e z ≠ 0) (A B : Dual) :
    stitch (A.comp (fderiv ℝ e z)) (B.comp (fderiv ℝ e z)) =
      ‖deriv e z‖^2 * stitch A B := by
  rw [stitch_two, stitch_two, ← ContinuousLinearMap.add_comp, dual_norm he hn,
    dual_norm he hn, dual_norm he hn]; ring

end

section
variable {e : OpenPartialHomeomorph ℂ ℂ}

lemma spin_natural {h' φ' : ℂ → ℝ} {z : ℂ} (hz : z ∈ e.source)
    (he : AnalyticAt ℂ e z)
    (a : p z = (q (e z)).comp (fderiv ℝ e z))
    (b : f z = g (e z))
    (c : h =ᶠ[𝓝 z] h' ∘ e)
    (d : φ =ᶠ[𝓝 z] φ' ∘ e)
    (ch : DifferentiableAt ℝ h' (e z))
    (dh : DifferentiableAt ℝ φ' (e z)) :
    spin p f h φ z = ‖deriv e z‖^2 * spin q g h' φ' (e z) := by
  have de := he.differentiableAt.restrictScalars ℝ
  have n := Arcs.Surface.Riemann.deriv_ne hz he
  rw [spin, a, b, c.fderiv_eq, fderiv_comp z ch de, d.self_of_nhds, Function.comp_apply,
    d.fderiv_eq, fderiv_comp z dh de, stitch_dual he n, stitch_dual he n, spin]
  ring

lemma Gaps.pull (a : Gaps e.target g) (he : ∀ z ∈ e.source, AnalyticAt ℂ e z) :
    Gaps e.source (fun z => ‖deriv e z‖^2 * g (e z)) := by
  have H z hz :=
    ((he z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt (s := e.source)
  rw [← e.image_source_eq_target, Gaps,
    integral_image_eq_integral_abs_det_fderiv_smul _ e.open_source.measurableSet H e.injOn,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul _ e.open_source.measurableSet H e.injOn] at a
  refine Gaps.congr a e.open_source fun z hz => ?_
  rw [Arcs.Surface.det_of_hasDeriv (he z hz).differentiableAt.hasDerivAt, abs_sq, smul_eq_mul]

lemma Weak.chain (hf : Weak e.source f p) (hg : Weak e.target g q)
    (he : ∀ z ∈ e.source, AnalyticAt ℂ e z)
    (hi : ∀ z ∈ e.target, AnalyticAt ℂ e.symm z)
    (eq : EqOn f (g ∘ e) e.source) :
    ∀ᵐ z ∂volume.restrict e.source, p z = (q (e z)).comp (fderiv ℝ e z) := by
  let r z := (q (e z)).comp (fderiv ℝ e z)
  have key (h : Dual) (hs : HarmonicOnNhd h e.source)
      (ht : HarmonicOnNhd (h ∘ e.symm) e.target) :
      ∀ᵐ z ∂volume.restrict e.source, stitch (p z) h - stitch (r z) h = 0 := by
    refine killed e.open_source fun φ hp => ?_
    have hc z hz : ContDiffAt ℝ 1 (φ ∘ e.symm) z :=
      hp.c.contDiffAt.comp z (hi z hz).restrictScalars.contDiffAt
    have T := hg.harmonic' e.open_target ht (fun z hz => (hc z hz).contDiffWithinAt)
      (hp.k.image_of_continuousOn (e.continuousOn.mono hp.sub))
      ((image_mono hp.sub).trans e.mapsTo.image_subset)
      (fun z hz => show φ (e.symm z) = 0 from image_eq_zero_of_notMem_tsupport (fun hm =>
        hz.2 ⟨_, hm, e.right_inv hz.1⟩))
    have P : Gaps e.source (spin r f h φ) := (T.pull he).congr e.open_source fun z hz =>
      spin_natural hz (he z hz) rfl (eq hz)
        ((e.eventually_left_inverse hz).mono (fun _ ew => congrArg h ew.symm))
        ((e.eventually_left_inverse hz).mono (fun _ ew => congrArg φ ew.symm))
        ((ht _ (e.map_source hz)).1.differentiableAt (by decide))
        ((hc _ (e.map_source hz)).differentiableAt one_ne_zero)
    refine ((hf.harmonic e.open_source hs hp).sub P).congr e.open_source fun z _ => ?_
    rw [spin,spin,h.fderiv]
    ring
  have R := key reCLM (fun _ _ => analyticAt_id.harmonicAt_re)
    (fun z hz => (hi z hz).harmonicAt_re)
  have J := key imCLM (fun _ _ => analyticAt_id.harmonicAt_im)
    (fun z hz => (hi z hz).harmonicAt_im)
  filter_upwards [R, J] with z a b
  apply sub_eq_zero.mp
  change p z - r z = 0
  rw [← norm_eq_zero, ← sq_eq_zero_iff, ← dual_sq]
  simp [stitch, sub_eq_zero] at a b
  simp [a,b]
end

lemma Weak.unique (hf : Weak U f p) (hg : Weak U g q)
    (op : IsOpen U) (eq : EqOn f g U) : p =ᵐ[volume.restrict U] q := by
  let e := OpenPartialHomeomorph.ofSet U op
  have h := Weak.chain (e := e) hf hg (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_id) eq
  filter_upwards [h] with z hz
  exact hz.trans (by change (q z).comp (fderiv ℝ id z) = _; rw [fderiv_id]; rfl)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {u v : S → ℝ} {P Q : Fields S} {Ω : Set S}

lemma open_part (op : IsOpen Ω) (c : Tile S) : IsOpen (part Ω c) :=
  c.isOpen_inter_preimage op

lemma WeakOn.sub (hu : WeakOn Ω u P) (hv : WeakOn Ω v Q) (op : IsOpen Ω) :
    WeakOn Ω (u-v) (P-Q) :=
  fun c => (hu c).sub (hv c) (open_part op c)

lemma WeakOn.unique (hu : WeakOn Ω u P) (hv : WeakOn Ω v Q)
    (op : IsOpen Ω) (e : EqOn u v Ω) (c : Tile S) :
    P c =ᵐ[volume.restrict (part Ω c)] Q c :=
  (hu c).unique (hv c) (open_part op c) fun _ hz => e hz.2

lemma WeakOn.chain (hu : WeakOn Ω u P) (op : IsOpen Ω) (c d : Tile S) :
    ∀ᵐ z ∂volume.restrict (c.trans d.symm).source, z ∈ part Ω c →
      P c z = (P d ((c.trans d.symm) z)).comp (fderiv ℝ (c.trans d.symm) z) := by
  let e := (c.trans d.symm).restr (part Ω c)
  have src : e.source = (c.trans d.symm).source ∩ part Ω c := by
    rw [OpenPartialHomeomorph.restr_source, (open_part op _).interior_eq]
  rw [← ae_restrict_iff' (open_part op _).measurableSet,
    Measure.restrict_restrict (open_part op _).measurableSet, inter_comm, ← src]
  refine Weak.chain (e := e) ((hu c).mono (by rw [src]; exact inter_subset_right))
    ((hu d).mono (fun z hz => ?_))
    (fun _ hz => c.analytic_change d hz.1.1 hz.1.2)
    (fun _ hz => d.analytic_change c hz.1.1 hz.1.2)
    (fun z hz => congrArg u (d.right_inv hz.1.2).symm)
  have m : c (c.symm (d z)) ∈ Ω := (interior_subset hz.2).2
  rw [c.right_inv (show d z ∈ c.target from hz.1.2)] at m
  exact ⟨hz.1.1,m⟩

/-! ## Measuring and signed integration -/

variable {F G : Tile S → ℂ → ℝ}

@[expose] def Pattern (Ω : Set S) (F : Tile S → ℂ → ℝ) : Prop :=
  ∀ (c d : Tile S), ∀ᵐ z ∂volume.restrict (c.trans d.symm).source, z ∈ part Ω c →
    F c z = ‖deriv (c.trans d.symm) z‖ ^ 2 * F d ((c.trans d.symm) z)

lemma Pattern.neg (h : Pattern Ω F) : Pattern Ω (-F) := by
  intro c d
  filter_upwards [h c d] with z eq hz using by simp [eq hz]

lemma WeakOn.pattern (hu : WeakOn Ω u P) (op : IsOpen Ω) :
    Pattern Ω (fun c z => ‖P c z‖^2 / 2) := by
  intro c d
  filter_upwards [ae_restrict_mem (c.trans d.symm).open_source.measurableSet,
    hu.chain op c d] with z m eq hz
  have he : AnalyticAt ℂ (c.trans d.symm) z := c.analytic_change d m.1 m.2
  rw [eq hz, dual_norm he (c.deriv_change_ne d m.1 m.2), mul_div_assoc]

variable [IsSurface S] [MeasurableSpace S] [BorelSpace S]

@[expose] def Halo (Ω : Set S) (F : Tile S → ℂ → ℝ) (μ : Measure S) : Prop :=
  ∀ (c : Tile S) (K : Set ℂ), MeasurableSet K → K ⊆ c.source →
    μ (c '' K) = ∫⁻ z in K ∩ part Ω c, ENNReal.ofReal (F c z)

lemma Pattern.halo (h : Pattern Ω F) (op : IsOpen Ω) : ∃ μ, Halo Ω F μ := by
  let D : Dye S := fun c => (part Ω c).indicator fun z => ENNReal.ofReal (F c z)
  have hd : D.Change id D := by
    intro c d
    let e := c.trans d.symm
    change ∀ᵐ z ∂volume.restrict e.source, D c z =
      ENNReal.ofReal (‖deriv e z‖^2) * D d (e z)
    filter_upwards [ae_restrict_mem e.open_source.measurableSet, h c d] with z hz eq
    have m : e z ∈ part Ω d ↔ z ∈ part Ω c := by
      rw [part, part, mem_inter_iff, mem_inter_iff, and_iff_right (show z ∈ c.source from hz.1),
        and_iff_right (show e z ∈ d.source from d.map_target hz.2)]
      change d (d.symm (c z)) ∈ Ω ↔ c z ∈ Ω
      rw [d.right_inv (show c z ∈ d.target from hz.2)]
    dsimp [D]
    by_cases zp : z ∈ part Ω c
    · rw [indicator_of_mem zp, indicator_of_mem (m.mpr zp), eq zp,
        ENNReal.ofReal_mul (sq_nonneg _)]
    · rw [indicator_of_notMem zp, indicator_of_notMem (mt m.mp zp), mul_zero]
  refine ⟨D.measure id, fun c K m sub => ?_⟩
  refine (Dye.change_id_measure hd c m sub (c.injOn.mono sub)).trans ?_
  rw [inter_comm]; exact setLIntegral_indicator (open_part op c).measurableSet _

variable [CompactSpace S] {μ ν : Measure S}

lemma Halo.zero (h : Halo Ω F μ) (op : IsOpen Ω) {A : Set S} (ma : MeasurableSet A)
    (van : ∀ (c : Tile S), ∀ z ∈ part Ω c, c z ∈ A → F c z = 0) :
    μ A = 0 := by
  refine tileInduction (fun s => μ s = 0) A (by simp) ?_ ?_ ma
  · exact fun _ _ _ _ _ => measure_union_null
  intro c K m sub cov
  rw [h c K m sub]
  refine (setLIntegral_congr_fun (m.inter (open_part op c).measurableSet)
    (g := fun _ => 0) ?_).trans (by simp)
  intro z hz
  simp [van c _ hz.2 (cov (mem_image_of_mem _ hz.1))]

lemma WeakOn.track (hu : WeakOn Ω u P) (op : IsOpen Ω) :
    ∃ μ, Tracks Ω P μ ∧ μ Ωᶜ = 0 :=
  let ⟨μ,h⟩ := (hu.pattern op).halo op
  ⟨μ,h,h.zero op op.measurableSet.compl (fun _ _ hz m => (m hz.2).elim)⟩

lemma Tracks.uniq (a : Tracks Ω P μ) (b : Tracks Ω Q ν)
    (e : ∀ c, P c =ᵐ[volume.restrict (part Ω c)] Q c) : μ = ν := by
  ext A m
  refine tileInduction (fun s => μ s = ν s) A (by simp) ?_ ?_ m
  · intro s t _ mt hd x y
    rw [measure_union hd mt, x,y,measure_union hd mt]
  intro c K m sub _
  rw [a c K m sub, b c K m sub]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right (e c)]
    with z hz using by rw [hz]

/-- Additive signed mass certificate with total zero, given locally by F. -/
@[expose] def Serene (Ω : Set S) (F : Tile S → ℂ → ℝ) : Prop :=
  ∃ b : Set S → ℝ, b univ = 0 ∧
    (∀ A B, Disjoint A B → MeasurableSet B → b (A ∪ B) = b A + b B) ∧
    ∀ (c : Tile S) (K : Set ℂ), MeasurableSet K → K ⊆ c.source →
      IntegrableOn (F c) (K ∩ part Ω c) ∧
      b (c '' K) = ∫ z in K ∩ part Ω c, F c z

omit [IsSurface S] [BorelSpace S] [CompactSpace S] in
lemma Serene.add (a : Serene Ω F) (b : Serene Ω G) : Serene Ω (F+G) := by
  obtain ⟨u,u0,uadd,uc⟩ := a
  obtain ⟨v,v0,vadd,vc⟩ := b
  refine ⟨fun s => u s + v s, by simp [u0,v0], ?_, fun c K m sub => ?_⟩
  · intro A B hd hm
    dsimp only
    rw [uadd A B hd hm, vadd A B hd hm]; ring
  obtain ⟨i,e⟩ := uc c K m sub
  obtain ⟨j,f⟩ := vc c K m sub
  exact ⟨i.integrable.add j, by dsimp only; rw [e,f, ← integral_add i j]; rfl⟩

omit [IsSurface S] [BorelSpace S] [CompactSpace S] in
lemma Serene.zero : Serene (S := S) Ω 0 :=
  ⟨fun _ => 0, rfl, fun _ _ _ _ => by simp, fun _ _ _ _ => ⟨integrable_zero .., by simp⟩⟩

omit [IsSurface S] [BorelSpace S] [CompactSpace S] in
lemma Serene.congr (a : Serene Ω F) (op : IsOpen Ω)
    (e : ∀ c, EqOn (F c) (G c) (part Ω c)) : Serene Ω G := by
  obtain ⟨u,u0,uadd,uc⟩ := a
  refine ⟨u,u0,uadd,fun c K m sub => ?_⟩
  obtain ⟨i,w⟩ := uc c K m sub
  have h := m.inter (open_part op c).measurableSet
  exact ⟨i.congr_fun ((e c).mono inter_subset_right) h, w.trans
    (setIntegral_congr_fun h ((e c).mono inter_subset_right))⟩

lemma Halo.in_tile (h : Halo Ω F μ) (op : IsOpen Ω) (c : Tile S)
    (m : MeasurableSet K) (sub : K ⊆ c.source)
    (van : ∀ d, ∀ z ∈ part Ω d, d z ∉ c '' K → F d z = 0) :
    μ univ = ∫⁻ z in K ∩ part Ω c, ENNReal.ofReal (F c z) := by
  have mi := SurfaceMetric.measurableSet_image _ m sub
  rw [← measure_add_measure_compl mi, h.zero op mi.compl van, add_zero, h c K m sub]

lemma Pattern.serene (h : Pattern Ω F) (op : IsOpen Ω) (c : Tile S)
    (hm : ∀ d, AEStronglyMeasurable (F d) (volume.restrict (part Ω d)))
    (m : MeasurableSet K) (sub : K ⊆ c.source)
    (van : ∀ d, ∀ z ∈ part Ω d, d z ∉ c '' K → F d z = 0)
    (gap : Gaps (K ∩ part Ω c) (F c)) :
    Serene Ω F := by
  obtain ⟨μ,a⟩ := h.halo op
  obtain ⟨ν,b⟩ := h.neg.halo op
  have w := a.in_tile op c m sub van
  have y := b.in_tile op c m sub fun d z hz hx => by simp [van d z hz hx]
  have : IsFiniteMeasure μ := ⟨by rw [w]; exact gap.1.integrable.lintegral_lt_top⟩
  have : IsFiniteMeasure ν := ⟨by rw [y]; exact gap.1.integrable.neg.lintegral_lt_top⟩
  refine ⟨fun s => μ.real s - ν.real s, ?_, ?_, fun d k mk inc => ?_⟩
  · dsimp only [measureReal_def]
    rw [w,y, ← gap.2]; exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part gap.1).symm
  · intro A B hd m
    dsimp only
    rw [measureReal_union hd m, measureReal_union hd m]
    ring
  have i : IntegrableOn (F d) (k ∩ part Ω d) := by
    have meas := (hm d).mono_measure
      (Measure.restrict_mono (show k ∩ part Ω d ⊆ _ from inter_subset_right) le_rfl)
    refine ⟨meas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr
      ⟨measure_lt_top μ (d '' k), measure_lt_top ν (d '' k)⟩)
    rw [a d k mk inc, b d k mk inc,
      ← lintegral_add_left' meas.aemeasurable.ennreal_ofReal]
    refine lintegral_mono fun z => ?_
    rw [Real.norm_eq_abs, abs_eq_max_neg, ENNReal.ofReal_max]
    exact max_le le_self_add le_add_self
  refine ⟨i,?_⟩
  dsimp only [measureReal_def]
  rw [a d k mk inc, b d k mk inc]
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part i).symm

omit [IsSurface S] [BorelSpace S] [CompactSpace S] in
lemma Tracks.tile [IsFiniteMeasure μ] (hu : WeakOn Ω u P) (tr : Tracks Ω P μ)
    (c : Tile S) (m : MeasurableSet K) (sub : K ⊆ c.source) :
    IntegrableOn (fun z => ‖P c z‖^2 / 2) (K ∩ part Ω c) ∧
      μ.real (c '' K) = ∫ z in K ∩ part Ω c, ‖P c z‖^2 / 2 := by
  have s := ((hu c).covector.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono (show K ∩ part Ω c ⊆ _ from inter_subset_right) le_rfl))
  have i : IntegrableOn (fun z => ‖P c z‖^2 / 2) (K ∩ part Ω c) := by
    refine ⟨((continuous_norm.pow 2).div_const
      (2 : ℝ)).comp_aestronglyMeasurable s, (hasFiniteIntegral_iff_ofReal
      (.of_forall fun z => by dsimp; positivity)).mpr ?_⟩
    rw [← tr c K m sub]
    exact measure_lt_top ..
  refine ⟨i, ?_⟩
  rw [measureReal_def,tr c K m sub, ← ofReal_integral_eq_lintegral_ofReal i]
  · exact ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)
  · exact .of_forall fun _ => by positivity

lemma Serene.compare [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hu : WeakOn Ω u P) (hv : WeakOn Ω v Q)
    (hu' : Tracks Ω P μ) (hv' : Tracks Ω Q ν)
    (cal : Serene Ω (fun c z => stitch (Q c z - P c z) (P c z))) :
    μ univ ≤ ν univ := by
  obtain ⟨b,b0,badd,bc⟩ := cal
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [← add_zero (μ univ).toReal, ← b0]
  refine tileInduction (fun s => μ.real s + b s ≤ ν.real s) univ ?_ ?_ ?_ .univ
  · simpa using le_of_eq (show b ∅ = 0 from by
      simpa using (badd ∅ ∅ disjoint_bot_left .empty).symm)
  · intro A B _ m hd x y
    rw [measureReal_union hd m, measureReal_union hd m, badd _ _ hd m]
    linarith
  intro c K m sub _
  obtain ⟨i,e⟩ := hu'.tile hu c m sub
  obtain ⟨j,f⟩ := hv'.tile hv c m sub
  obtain ⟨k,w⟩ := bc c K m sub
  rw [e,f,w, ← integral_add i k]
  refine integral_mono (i.integrable.add k) j fun z => ?_
  dsimp
  rw [stitch_two, sub_add_cancel]
  linarith [sq_nonneg ‖Q c z - P c z‖]

lemma stitch_meas {α : Type} [MeasurableSpace α] {M : Measure α} {a b : α → Dual}
    (ha : AEStronglyMeasurable a M) (hb : AEStronglyMeasurable b M) :
    AEStronglyMeasurable (fun z => stitch (a z) (b z)) M :=
  (show Continuous (Function.uncurry stitch) by
    unfold Function.uncurry stitch; fun_prop).comp_aestronglyMeasurable (ha.prodMk hb)

lemma Weak.spin_meas (hf : Weak U f p) (op : IsOpen U)
    (hc : ContDiffOn ℝ 1 φ U) :
    AEStronglyMeasurable (spin p f h φ) (volume.restrict U) :=
  ((hc.continuousOn.aestronglyMeasurable op.measurableSet).mul
    (stitch_meas hf.covector.aestronglyMeasurable
      (measurable_fderiv ℝ h).aestronglyMeasurable)).add
    (hf.func.aestronglyMeasurable.mul (stitch_meas
      (measurable_fderiv ℝ φ).aestronglyMeasurable (measurable_fderiv ℝ h).aestronglyMeasurable))

lemma spin_out {z : ℂ} (hφ : φ =ᶠ[𝓝 z] 0) : spin p f h φ z = 0 := by
  simp [spin,stitch,hφ.self_of_nhds,hφ.fderiv_eq]

lemma Gaps.trim (op : IsOpen U) (hk : IsCompact K) (gap : Gaps U (spin p f h φ))
    (off : EqOn φ 0 (U \ K)) :
    Gaps (K ∩ U) (spin p f h φ) := by
  refine ⟨gap.1.mono_set inter_subset_right, Eq.trans ?_ gap.2⟩
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    op.measurableSet inter_subset_right ?_).symm
  intro z hz
  exact spin_out (off.eventuallyEq_of_mem
    ((op.sdiff hk.isClosed).mem_nhds ⟨hz.1, fun m => hz.2 ⟨m,hz.1⟩⟩))

/-! ## Localization -/

open scoped Manifold ContDiff

/-- Criterion at x. -/
@[expose] def Beat (Ω : Set S) (u v : S → ℝ) (Q : Fields S) (x : S) : Prop :=
  ∃ (c : Tile S) (K : Set ℂ), IsCompact K ∧ K ⊆ c.source ∧ c '' K ∈ 𝓝 x ∧
    ∀ φ, ContDiffOn ℝ 1 φ c.source → EqOn φ 0 (c.source \ K) →
      Gaps (K ∩ part Ω c) (spin (Q c) (v ∘ c) (u ∘ c) φ)

omit [MeasurableSpace S] [BorelSpace S] [CompactSpace S] in
lemma WeakOn.beat (hv : WeakOn Ω v Q) (op : IsOpen Ω)
    (hu : ∀ c : Tile S, HarmonicOnNhd (u ∘ c) (part Ω c)) {x : S} (hx : x ∈ Ω) :
    Beat Ω u v Q x := by
  obtain ⟨c,hc,rfl⟩ := Tile.exists_center x
  obtain ⟨K,k,m,inc⟩ := exists_compact_subset (open_part op c)
    (show 0 ∈ part Ω c from ⟨hc,hx⟩)
  refine ⟨c,K,k,inc.trans inter_subset_left,?_,fun φ sm off => ?_⟩
  · rw [← c.map_nhds_eq hc]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp m)
  have z : EqOn φ 0 (part Ω c \ K) := fun _ hz => off ⟨hz.1.1,hz.2⟩
  exact ((hv c).harmonic' (open_part op c) (hu c)
    (sm.mono inter_subset_left) k inc z).trim (open_part op c) k z

lemma WeakOn.calm (hv : WeakOn Ω v Q) (op : IsOpen Ω)
    (hu : ∀ c : Tile S, HarmonicOnNhd (u ∘ c) (part Ω c))
    (loc : ∀ x, x ∉ Ω → Beat Ω u v Q x) :
    Serene Ω (fun c z => stitch (Q c z) (fderiv ℝ (u ∘ c) z)) := by
  let M w (c : Tile S) := spin (Q c) (v ∘ c) (u ∘ c) (w ∘ c)
  let smooth (w : S → ℝ) := ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ w
  have sm {w} (h : smooth w) (c : Tile S) z (hz : z ∈ c.source) :
      ContDiffAt ℝ 1 (w ∘ c) z :=
    (contMDiffAt_iff_contDiffAt.mp ((h _).comp z (MeromorphicJets.soft (c.hol hz)))).of_le (by simp)
  suffices a : Serene Ω (M 1) from a.congr op fun c z _ => by
    simp [M,spin,Function.comp_def,stitch]
  refine patches smooth (fun w => Serene Ω (M w)) (f := 1)
    contMDiff_const (isClosed_tsupport _).isCompact ?_ ?_ ?_
  · exact fun _ => Serene.zero.congr op fun c z _ => by simp [M,spin,Function.comp_def,stitch]
  · intro w w' h h' a b
    refine (a.add b).congr op fun c z hz => ?_
    dsimp only [M, spin, Pi.add_apply]
    rw [show (w+w') ∘ c = w ∘ c + w' ∘ c from rfl,
      fderiv_add ((sm h c z hz.1).differentiableAt one_ne_zero)
        ((sm h' c z hz.1).differentiableAt one_ne_zero)]
    simp only [Pi.add_apply, stitch, add_apply]
    ring
  -- As in WeakCalculus.RelativeThetaMatrix
  have := MeromorphicJets.surface_real (S := S)
  intro x _
  obtain ⟨c,K,k,inc,m,gap⟩ :=
    (em (x ∈ Ω)).elim (hv.beat op hu) (loc x)
  obtain ⟨b,hz,ho,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ)
    (n := ⊤) (isOpen_interior (s := c '' K)).isClosed_compl (isClosed_singleton (x := x))
    (disjoint_compl_left.mono_right (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr m)))
  refine ⟨b, ho.filter_mono (nhds_le_nhdsSet (mem_singleton x)), fun y hy =>
    ⟨hy.mul b.contMDiff, ?_, hy.mul (contMDiff_const.sub b.contMDiff)⟩⟩
  let w := y * ⇑b
  have ws : smooth w := hy.mul b.contMDiff
  have pat : Pattern Ω (M w) := by
    intro d e
    let r := d.trans e.symm
    filter_upwards [hv.chain op d e, ae_restrict_mem r.open_source.measurableSet] with z eq m dp
    have s {z} (m : z ∈ r.source) : d z = e (r z) := (e.right_inv m.2).symm
    have e1 : r z ∈ e.source := e.map_target m.2
    have ep : r z ∈ part Ω e := ⟨e1, show e (r z) ∈ Ω from (s m) ▸ (show d z ∈ Ω from dp.2)⟩
    exact spin_natural m (d.analytic_change e m.1 m.2) (eq dp) (congrArg v (s m))
      ((eventually_mem_set.mpr (r.open_source.mem_nhds m)).mono (fun _ m' => congrArg u (s m')))
      ((eventually_mem_set.mpr (r.open_source.mem_nhds m)).mono (fun _ m' => congrArg w (s m')))
      ((hu e _ ep).1.differentiableAt (by decide)) ((sm ws _ _ e1).differentiableAt one_ne_zero)
  have out z (m : z ∉ c '' K) : w =ᶠ[𝓝 z] 0 :=
    (hz.filter_mono (nhds_le_nhdsSet (show z ∉ interior (c '' K) from
      fun e => m (interior_subset e)))).mono fun _ e => by simp [w,e]
  refine pat.serene op c ?_ k.measurableSet inc
    (fun d z dp m => spin_out ((out _ m).comp_tendsto (d.continuousAt dp.1))) ?_
  · intro d
    exact (hv d).spin_meas (open_part op d) fun z dp => (sm ws d z dp.1).contDiffWithinAt
  refine gap _ (fun z zc => (sm ws c z zc).contDiffWithinAt)
    (fun z zm => (out (c z) ?_).self_of_nhds)
  rintro ⟨t,mt,e⟩
  exact zm.2 ((c.injOn (inc mt) zm.1 e) ▸ mt)

end Fleck

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
