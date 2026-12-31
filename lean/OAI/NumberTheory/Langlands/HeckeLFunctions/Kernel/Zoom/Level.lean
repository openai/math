module

public import OAI.NumberTheory.Langlands.TimeGroup.LogTail
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Core
public import OAI.LieTheory.Langlands.SmoothDefs
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Regular
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Smooth
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Tails
public import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.LieTheory.Langlands.Deriv
import OAI.LieTheory.Langlands.SmoothBasic
import OAI.LieTheory.Langlands.Local
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.TimeGroup.Majorant
import OAI.NumberTheory.Langlands.TimeGroup.LogTail.LogTailIntegral
import Mathlib.Analysis.Calculus.MeanValue
import OAI.NumberTheory.Langlands.Deduction
import OAI.NumberTheory.Langlands.RegBasic
import OAI.NumberTheory.Langlands.MotionMeasure
import OAI.NumberTheory.Langlands.PrimeLie
import OAI.LieTheory.Langlands.Bump
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Basic

/-!
# Fixed-level regularization estimates

Paper 3 §26
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

open LieTheory.Langlands MeasureTheory.Langlands

/-! ## First-order estimates on a Lie level -/

section

open _root_.MeasureTheory TimeGroup LieAlg

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]

def Bounded (M : ℝ) (f : TimeGroup G → ℂ) : Prop :=
  (∀ z, ‖f z‖ ≤ M) ∧ ∀ z, ‖leftD f z‖ ≤ M

attribute [local instance 100] LieRing.ofAssociativeRing in
variable (G) in
private lemma box_exp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (z : TimeGroup G), z ∈ expBox r →
      ∃ Y, ‖Y‖ ≤ C * r ∧ exp Y = z := by
  let L : (ℝ × LieAlg G) →L[ℝ] LieAlg (TimeGroup G) :=
    LinearMap.toContinuousLinearMap
      ((prodEquiv _ _).symm.toLinearEquiv.toLinearMap.comp
        (equivReal.symm.toLinearEquiv.toLinearMap.prodMap .id))
  refine ⟨‖L‖, norm_nonneg L, ?_⟩
  rintro r z ⟨ht,X,hX,h⟩
  let p := (z.1.toAdd,X)

  have np : ‖p‖ ≤ r := by rw [Prod.norm_def]; exact max_le ht hX
  refine ⟨L p, (L.le_opNorm p).trans (mul_le_mul_of_nonneg_left np (norm_nonneg _)), ?_⟩
  change exp ((prodEquiv _ _).symm (equivReal.symm z.1.toAdd, X)) = z
  rw [exp_prod, LieEquiv.apply_symm_apply, exp_real]
  simp [h]

private lemma exp_le {f : TimeGroup G → ℂ} (c : Smooth f) {M : ℝ} (hf : Bounded M f)
    (X : LieAlg (TimeGroup G)) : ‖f (exp X) - f 1‖ ≤ M * ‖X‖ := by
  have h (t : ℝ) : HasDerivAt (fun y => f (exp (y • X))) (leftD f (exp (t • X)) X) t := by
    have d := (c.isCAt (exp (t • X))).hasDerivAt (by simp) X
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at d ⊢
    simpa [exp_add_smul, leftDeriv] using d
  have b g : ‖leftD f g X‖ ≤ M * ‖X‖ :=
    (leftD f g).le_of_opNorm_le (hf.2 g) X
  simpa using convex_univ (𝕜 := ℝ) (E := ℝ) |>.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (h t).hasDerivWithinAt) (fun t _ => b _) (Set.mem_univ 0) (Set.mem_univ 1)

omit [TopologicalSpace G] [IsCompactLie G] in
private lemma shift_x (a z : TimeGroup G) : (a * z * a⁻¹).1 = z.1 := by
  simp [mul_comm a.1 z.1]

variable (G) in
/-- One majorant after subtracting value-at-one times a fixed bump,
uniform in test and conjugator. -/
lemma guard (ψ : TimeGroup G → ℂ) (cp : Smooth ψ) (bp : ∀ z, ‖ψ z‖ ≤ 1)
    (one : ψ 1 = 1) (T : ℝ) (sp : Nuc.Box T ψ)
    [MeasurableSpace G] [BorelSpace G]
    {μ : Measure (TimeGroup G)} (ht : LogTail μ) :
    ∃ g : TimeGroup G → ℝ, Measurable g ∧ Integrable g μ ∧ g 1 = 0 ∧
      (∀ z, 0 ≤ g z) ∧
      ∀ (f : TimeGroup G → ℂ), Smooth f → Nuc.Box T f →
        ∀ M : ℝ, 0 < M → Bounded M f →
          ∀ a z, ‖f (a*z*a⁻¹) - f 1 * ψ (a*z*a⁻¹)‖ ≤ M * g z := by
  obtain ⟨C,hC,hC'⟩ := box_exp G
  obtain ⟨L,hL,hL'⟩ := bound_expBox cp
  let S := {v : TimeGroup G → ℝ // Continuous v ∧
    (∀ z, v z ≤ 2) ∧ v 1 = 0 ∧ (∀ z, T < |z.1.toAdd| → v z = 0) ∧
    ∀ r ∈ Set.Ioc 0 1, ∀ z ∈ expBox r, v z ≤ (C+L)*r}

  let Z : S := ⟨fun _ => 0, continuous_const, fun _ => by norm_num, rfl, fun _ _ => rfl,
    fun _ hr _ _ => mul_nonneg (add_nonneg hC hL) hr.1.le⟩
  have : Nonempty S := ⟨Z⟩
  let g z := ⨆ v : S, v.val z
  have bd z : BddAbove (Set.range fun v : S => v.val z) :=
    ⟨2, by rintro _ ⟨v,rfl⟩; exact v.property.2.1 z⟩
  have pos z : 0 ≤ g z := le_ciSup (bd z) Z
  have m : Measurable g :=
    (lowerSemicontinuous_ciSup bd fun v => v.property.1.lowerSemicontinuous).measurable
  refine ⟨g, m, ?_, ?_, pos, ?_⟩
  · refine ht.integrable (M := 2) (T := T) (L := C+L) m.aestronglyMeasurable ?_ ?_ ?_
    · intro z
      rw [Real.norm_of_nonneg (pos z)]
      exact ciSup_le fun v => v.property.2.1 z
    · intro z hz
      exact le_antisymm (ciSup_le fun v => (v.property.2.2.2.1 z hz).le) (pos z)
    · intro r hr z hz
      rw [Real.norm_of_nonneg (pos z)]
      exact ciSup_le fun v => v.property.2.2.2.2 r hr z hz
  · exact le_antisymm (ciSup_le fun v => v.property.2.2.1.le) (pos _)
  · intro f c w M hM bf a z
    let u x := a*x*a⁻¹
    rw [← div_le_iff₀' hM]
    refine le_ciSup (bd z) ⟨fun x => ‖f (u x) - f 1 * ψ (u x)‖ / M, ?_,?_,?_,?_,?_⟩
    · have := c.continuous
      have := cp.continuous
      unfold u
      fun_prop
    · intro x
      rw [div_le_iff₀' hM, mul_two]
      refine (norm_sub_le ..).trans (add_le_add (bf.1 _) ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (bp _)).trans (bf.1 _)
    · simp [u,one]
    · intro x hx
      have hu : T < |(u x).1.toAdd| := by rwa [show (u x).1 = x.1 from shift_x ..]
      simp [w _ hu, sp _ hu]
    · intro r hr x hx
      have hu : u x ∈ expBox r := expBox_conj hx a
      rw [div_le_iff₀' hM, add_mul, mul_add]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f 1) _).trans (add_le_add ?_ ?_)
      · obtain ⟨X,hX,e⟩ := hC' _ _ hu
        rw [← e]
        exact (exp_le c bf X).trans (mul_le_mul_of_nonneg_left hX hM.le)
      · rw [norm_sub_rev, ← mul_sub_one, norm_mul]
        exact mul_le_mul (bf.1 _) (by simpa [one] using hL' r hr _ hu) (norm_nonneg _) hM.le

lemma bounded_exists {f : TimeGroup G → ℂ} (c : Smooth f) (s : HasCompactSupport f) :
    ∃ M : ℝ, 0 < M ∧ Bounded M f := by
  have sd : HasCompactSupport (leftD f) := by
    refine HasCompactSupport.of_support_subset_isCompact s (fun z hz => ?_)
    by_contra hn
    have eqn : f =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
    have eqv : (fun X => f (z * exp X)) =ᶠ[nhds 0] (fun _ => 0) :=
      eqn.comp_tendsto (tendsto_coord z)
    exact hz (by simp [leftD, eqv.fderiv_eq])
  obtain ⟨A,a⟩ := s.exists_bound_of_continuous c.continuous
  obtain ⟨B,b⟩ := sd.exists_bound_of_continuous
    ((c.leftD (m := 0) (by simp)).continuous)
  obtain ⟨M,hM⟩ := exists_gt (max 0 (max A B))
  obtain ⟨m,a',b'⟩ := (show 0 < M ∧ A < M ∧ B < M by simpa using hM)
  exact ⟨M,m,fun z => (a z).trans a'.le, fun z => (b z).trans b'.le⟩

end

/-! ## Fixed-level regularization estimates -/

section

/-! ## All-place bound by an absolute majorant -/

section

open _root_.MeasureTheory _root_.Filter FundamentalCurve

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma orbit (x : PlacePt K) (a : TimeGroup K) (f : TimeGroup K → ℂ) :
    bar (a • x) f = bar x (fun z => f (a*z*a⁻¹)) := by
  apply smul_right_injective _ (Real.exp_pos a.1.toAdd).ne'
  exact (bar_both x a f).symm.trans (bar_smul _ _ (fun z => f (a*z*a⁻¹)))

variable [Wave K] [WaveContact K]

private lemma uniform_aux {g : TimeGroup K → ℝ} (hg : Integrable g (Wave.omega K))
    (nn : ∀ z, 0 ≤ g z) (b : ℝ) (x : PlacePt K)
    (h : ∀ y : PlacePt K, Integrable g y.symContact → y.rational = x.rational →
      b ≤ ∫ z, g z ∂y.symContact) :
    b ≤ ∫ z, g z ∂(Wave.omega K) := by
  have hi := WaveContact.integrable_integral hg
  let s := placeFiber K (.id ℚ) x.rational
  rw [WaveContact.omega_integral hg]
  refine le_trans ?_ (setIntegral_le_integral (s := s) hi
    (ae_of_all _ fun y => integral_nonneg nn))
  have m : placeMeasure K s = 1 := placeMeasure_apply ..
  calc
    b = ∫ _ in s, b ∂(placeMeasure K) := by simp [Measure.real, m]
    _ ≤ _ := by
      refine integral_mono_ae (integrableOn_const (by simp [m])) hi.integrableOn ?_
      filter_upwards [ae_restrict_of_ae (WaveContact.ae_integrable hg),
        ae_restrict_mem (measurableSet_placeFiber ..)] with y hy e using h y hy e

/-- A uniform-in-place estimate for vanishing-at-one profiles controlled
after all conjugations. -/
lemma uniform {g : TimeGroup K → ℝ} (hg : Integrable g (Wave.omega K))
    {T : ℝ} {f : TimeGroup K → ℂ} (w : Nuc.Box T f) (zero : f 1 = 0)
    (bound : ∀ a z, ‖f (a*z*a⁻¹)‖ ≤ g z) (x : PlacePt K) :
    ‖bar x f‖ ≤ Real.exp (T/2) * ∫ z, g z ∂(Wave.omega K) := by
  have pos z : 0 ≤ Real.exp (T/2) * g z :=
    mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (bound 1 z))
  rw [← integral_const_mul]
  refine uniform_aux (hg.const_mul _) pos _ x fun y hy e => ?_
  obtain ⟨a,ha⟩ := (y.rational_eq x).mp e
  rw [← ha, orbit, bar, PlacePt.reg_unsub _ _ (by simp [zero])]
  refine norm_integral_le_of_norm_le hy (ae_of_all _ fun z => ?_)
  rw [normalize, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases h : T < |z.1.toAdd|
  · have i : f (a*z*a⁻¹) = 0 := w _ (by simpa [mul_comm a.1 z.1] using h)
    simpa [i] using pos z
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [le_abs_self z.1.toAdd]))
    (bound a z) (norm_nonneg _) (Real.exp_pos _).le

end

/-! ## C¹ distribution bound on each Lie level -/

open TimeGroup _root_.MeasureTheory FundamentalCurve _root_.Filter CompactlySupported

variable {K : Type} [Group K] [TopologicalSpace K]
variable (q : LieQuotient K)

def lift (f : TimeGroup q.G → ℂ) := f ∘ TimeGroup.map q.proj

lemma box {f} {T : ℝ} (h : Nuc.Box T f) : Nuc.Box T (lift q f) :=
  fun z => h (TimeGroup.map q.proj z)

private lemma bump :
    ∃ ψ : TimeGroup q.G → ℂ, IsGroupTest ψ ∧ (∀ z, ‖ψ z‖ ≤ 1) ∧ ψ 1 = 1 := by
  obtain ⟨p,c,s,-,b,h⟩ := exists_smooth_tsupport_local (x := (1 : TimeGroup q.G)) univ_mem
  refine ⟨fun z => (p z : ℂ), ⟨c.clm Complex.ofRealCLM, ?_⟩, ?_, ?_⟩
  · exact s.comp_left Complex.ofReal_zero
  · intro z
    simpa [abs_of_nonneg (b z).1] using (b z).2
  · simp [h.eq_of_nhds]

variable [GalCompact K]

lemma test {f} (h : IsGroupTest f) : CylTest (lift q f) :=
  cylTest_map h _

variable [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open _root_.NumberField in
/-- Fixed finite set of contributing orbits at a level and window. -/
lemma finite [PrimeDistribution K] (T : ℝ) :
    ∃ s : Set (Place ℚ), s.Finite ∧
      ∀ (f : TimeGroup q.G → ℂ), Nuc.Box T f →
        ∀ x : PlacePt K, x.rational ∉ s → bar x (lift q f) = 0 := by
  have ht : Tendsto (fun p : FinPlace ℚ => Real.log p.q) cofinite atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp FinPlace.tendsto_q_cofinite)
  obtain ⟨S,hS,H⟩ := ((eventually_goodPrime_ker q.proj).and
    (ht.eventually (eventually_gt_atTop T))).exists_mem
  refine ⟨FinPlace.toPlace '' Sᶜ ∪ Set.range NumberField.InfinitePlace.toPlace,
    (hS.image _).union (Set.finite_range _), fun f w x hx => ?_⟩
  cases e : x.rational with
  | infinite p => exact (hx (Or.inr ⟨p,e.symm⟩)).elim
  | finite p =>
    obtain ⟨hp,hlo⟩ := H p (show p ∈ S from by_contra fun h => hx (Or.inl ⟨p,h,e.symm⟩))

    refine (PlacePt.reg_eq_zero p e _ ?_ ?_).2
    · intro k hk
      have i : q.proj k = 1 := hp x e k hk
      simp [normalize, lift, i]
      rfl
    · intro z hz
      simp [normalize, box q w _ (hlo.trans_le hz)]

variable [LocalReg K]

lemma diag {f : TimeGroup K → ℂ} (h : CylTest f) :
    (∀ x, Regular x f) ∧ ∃ D : ℝ, ∀ x, ‖bar x f‖ ≤ D := by
  let b : C_c(TimeGroup K, ℂ) := ⟨⟨_, h.continuous⟩,h.hasCompactSupport⟩
  obtain ⟨hok,hc,hs⟩ := LocalReg.prescription (b := b) h
  exact ⟨fun x => (hok x).regular, hs.exists_bound_of_continuous hc⟩

lemma bar_sub {f g : TimeGroup K → ℂ} (hf : CylTest f) (hg : CylTest g)
    (c : ℂ) (x : PlacePt K) :
    bar x (f - c • g) = bar x f - c * bar x g := by
  let L : ℂ →L[ℝ] ℂ :=
    ((ContinuousLinearMap.lsmul ℂ ℂ (-c)).restrictScalars ℝ)
  rw [sub_eq_add_neg, ← neg_smul]
  change bar x (f + L ∘ g) = _
  have r := (diag hg).1 x
  rw [((diag hf).1 x).bar_add (r.clm L), r.bar_clm]
  change _ + (-c) * _ = _
  ring

variable [Wave K] [WaveContact K] [Wave.Tails K]

theorem bounded (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : TimeGroup q.G → ℂ), IsGroupTest f → Nuc.Box T f →
      ∀ M : ℝ, 0 < M → Bounded M f → ∀ x : PlacePt K, ‖bar x (lift q f)‖ ≤ C * M := by
  obtain ⟨ψ,tp,bp,one⟩ := bump q
  obtain ⟨D,hD⟩ := (diag (test q tp)).2
  obtain ⟨S,w⟩ := (show Nuc.Test ψ from ⟨tp.smooth.continuous,tp.hasCompactSupport⟩).box
  let U := max T S
  have wψ : Nuc.Box U ψ := w.mono (le_max_right _ _)
  obtain ⟨g,m,i,g1,_,hg⟩ := guard _ ψ tp.smooth bp one U wψ (Wave.Tails.bound q)
  let π := TimeGroup.map q.proj
  have i' : Integrable (g ∘ π) (Wave.omega K) := by
    apply (integrable_map_measure m.aestronglyMeasurable π.continuous.measurable.aemeasurable).mp
    rw [Wave.omegaOn, mapOffOne, mapOrZero_eq_map (by fun_prop)] at i
    refine (integrableOn_iff_integrable_of_support_subset (s := {1}ᶜ) ?_).mp i
    rintro z hz (rfl : z = 1)
    exact hz g1
  let C := Real.exp (U/2) * (∫ z, g (π z) ∂(Wave.omega K)) + D
  refine ⟨max C 0, le_max_right .., fun f tf wf M hM bf x => ?_⟩
  let u := f - f 1 • ψ
  have w' : Nuc.Box U f := wf.mono (le_max_left _ _)

  have wb := box q (w'.sub (wψ.smul (f 1)))
  have zu : lift q u 1 = 0 := by simp [lift,u,one]
  have bound (a z) : ‖lift q u (a * z * a⁻¹)‖ ≤ M * g (π z) := by
    change ‖u (π _)‖ ≤ _
    rw [map_mul,map_mul,map_inv]
    exact hg f tf.smooth w' M hM bf (π a) (π z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C 0) hM.le)
  have diff := uniform (i'.const_mul M) wb zu bound x
  change ‖bar x (lift q f - f 1 • lift q ψ)‖ ≤ _ at diff
  rw [bar_sub (test q tf) (test q tp), integral_const_mul] at diff
  unfold C
  rw [add_mul, mul_assoc, mul_comm _ M, mul_comm D M]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add diff ?_)
  rw [norm_mul]
  exact mul_le_mul (bf.1 _) (hD _) (norm_nonneg _) hM.le

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom
