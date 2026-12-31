module

public import OAI.LieTheory.Langlands.SmoothDefs
public import Mathlib.Topology.ContinuousMap.Compact
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Level
import OAI.LieTheory.Langlands.Local
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import OAI.LieTheory.Langlands.Deriv
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Smoothness in the conjugator (kern:distribution)

Paper 3 §26
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

open LieTheory.Langlands

/-! ## Smooth parameter dependence in sup norm -/

section

open _root_.Filter _root_.Topology LieAlg
open scoped ContDiff

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def Joint (f : E → G → F) : Prop := ∀ z, ContDiff ℝ ∞
  (fun p : E × LieAlg G => f p.1 (z * exp p.2))

variable {f : E → G → F}

lemma Joint.continuous (h : Joint f) : Continuous (Function.uncurry f) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,z⟩
  unfold ContinuousAt
  rw [nhds_prod_eq, ← map_nhds_coord z, ← map_id (f := 𝓝 x), prod_map_map_eq,
    ← nhds_prod_eq, tendsto_map'_iff]
  have := (h z).continuous.tendsto (x, 0)
  simp only [exp_zero, mul_one] at this
  exact this

omit [IsMatrixLie G] in
lemma Joint.partialD (h : Joint f) : Joint (fun x z => fderiv ℝ (fun y => f y z) x) := by
  intro z
  apply ContDiff.fderiv (m := ∞) _ contDiff_fst le_rfl
  exact (h z).comp (contDiff_snd.prodMk contDiff_fst.snd)

lemma Joint.diff (h : Joint f) (z : G) : Differentiable ℝ (fun y => f y z) := by
  have hk := (h z).comp (contDiff_id.prodMk (contDiff_const (c := 0)))
  simpa [Function.comp_def] using hk.differentiable (by simp)

private def switch {X : Type} [TopologicalSpace X] [CompactSpace X] :
    C(X,E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(X,F) := by
  let L (p : C(X,E →L[ℝ] F)) : E →ₗ[ℝ] C(X,F) :=
    { toFun := fun v => ⟨fun x => p x v, p.continuous.clm_apply continuous_const⟩
      map_add' := fun a b => ContinuousMap.ext fun x => map_add (p x) a b
      map_smul' := fun a b => ContinuousMap.ext fun x => map_smul (p x) a b }
  let L' : C(X,E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] C(X,F) :=
    { toFun := L
      map_add' := fun _ _ => LinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl }
  refine LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(X,E →L[ℝ] F)) (F := E) (G := C(X,F)) L' 1 fun p v => ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  exact fun x => (p x).le_of_opNorm_le (p.norm_coe_le_norm x) _

variable (s : Set G)

def Joint.pack (h : Joint f) (x : E) : C(s,F) :=
  ⟨fun z => f x z, h.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩

lemma Joint.pack_continuous (h : Joint f) : Continuous (h.pack s) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (h.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

variable [CompactSpace s]

private lemma deriv (h : Joint f) (x : E) :
    HasFDerivAt (h.pack s) (switch (h.partialD.pack s x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp
    ((h.partialD.pack_continuous s).continuousAt (x := x)) ε hε
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  refine (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
    (φ := h.partialD.pack s x z) (fun _ _ => h.diff z _) ?_ (Metric.mem_ball_self hr) hy
  intro u hu
  have hp := hr' hu
  rw [dist_eq_norm] at hp
  exact ((h.partialD.pack s u - h.partialD.pack s x).norm_coe_le_norm z).trans hp.le


theorem Joint.smooth (h : Joint f) : ContDiff ℝ ∞ (h.pack s) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => simpa using h.pack_continuous s
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (deriv s h x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (h.pack s) = switch ∘ h.partialD.pack s
      from funext fun x => (deriv s h x).fderiv]
    exact switch.contDiff.comp (ih h.partialD)

end

/-! ## Smoothness in the conjugator (kern:distribution) -/

section

open LieAlg TimeGroup _root_.Filter _root_.Topology
open scoped ContDiff

section Jet

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]

variable (G)

private def band (T : ℝ) : Set (TimeGroup G) := {z | |z.1.toAdd| ≤ T}

private lemma compact (T : ℝ) : IsCompact (band G T) := by
  let s : Set (Multiplicative ℝ) := {x | |x.toAdd| ≤ T}
  have : IsCompact s := by
    change IsCompact {x : ℝ | |x| ≤ T}
    simp_rw [abs_le]
    exact isCompact_Icc
  rw [show band G T = s ×ˢ Set.univ by ext; simp [band,s]]
  exact this.prod isCompact_univ

private instance (T : ℝ) : CompactSpace (band G T) :=
  isCompact_iff_compactSpace.mp (compact G T)

private def tests (T : ℝ) : Submodule ℂ (TimeGroup G → ℂ) where
  carrier := {f | Smooth f ∧ Nuc.Box T f}
  zero_mem' := ⟨isC_const, fun _ _ => rfl⟩
  add_mem' hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  smul_mem' c _ hx := ⟨hx.1.const_smul c, hx.2.smul c⟩

private def jets (T : ℝ) :
    tests G T →ₗ[ℂ] C(band G T, ℂ × (LieAlg (TimeGroup G) →L[ℝ] ℂ)) where
  toFun f := ⟨fun z => (f.val z, leftD f.val z),
    (f.property.1.continuous.prodMk
      (f.property.1.leftD (m := ∞) le_rfl).continuous).comp continuous_subtype_val⟩
  map_add' f g := ContinuousMap.ext fun z => Prod.ext rfl (fderiv_add
    ((f.property.1 z).differentiable (by simp) _)
    ((g.property.1 z).differentiable (by simp) _))
  map_smul' c f := ContinuousMap.ext fun z => Prod.ext rfl
    (fderiv_const_smul ((f.property.1 z).differentiable (by simp) _) c)

variable {G} {T : ℝ}

private lemma tests_test (f : tests G T) : IsGroupTest f.val := by
  refine ⟨f.property.1, HasCompactSupport.of_support_subset_isCompact (compact G T) ?_⟩
  exact fun _ hz => le_of_not_gt (fun h => hz (f.property.2 _ h))

private lemma jets_inj : Function.Injective (jets G T) := by
  intro f g e
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : |z.1.toAdd| ≤ T
  · exact congrArg (fun p => (p ⟨z,hz⟩).1) e
  · rw [f.property.2 _ (not_le.mp hz), g.property.2 _ (not_le.mp hz)]

private lemma jets_bound (f : tests G T) : Bounded ‖jets G T f‖ f.val := by
  suffices ∀ z, ‖(f.val z, leftD f.val z)‖ ≤ ‖jets G T f‖ from
    ⟨fun z => (le_max_left ..).trans (this z), fun z => (le_max_right ..).trans (this z)⟩
  intro z
  by_cases hz : |z.1.toAdd| ≤ T
  · exact (jets G T f).norm_coe_le_norm ⟨z,hz⟩
  have e : (fun X => f.val (z * exp X)) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [(tendsto_coord z).eventually
      ((compact G T).isClosed.isOpen_compl.mem_nhds (show z ∈ (band G T)ᶜ from hz))]
      with X hX
    exact f.property.2 _ (not_le.mp hX)
  rw [leftD,e.fderiv_eq,f.property.2 _ (not_le.mp hz),fderiv_fun_const]
  change ‖(0 : ℂ × (LieAlg (TimeGroup G) →L[ℝ] ℂ))‖ ≤ _
  exact (norm_zero.trans_le (norm_nonneg (jets G T f)))

private def rotate (f : tests G T) (a : TimeGroup G) : tests G T :=
  ⟨fun z => f.val (a*z*a⁻¹), by
    refine ⟨?_, fun z hz => f.property.2 _ (by simpa [mul_comm a.1 z.1] using hz)⟩
    exact (f.property.1.comp_mul_right _).comp_mul_left _⟩

private lemma spin (f : tests G T) : Smooth (fun a => jets G T (rotate f a)) := by
  intro a
  let F (X : LieAlg (TimeGroup G)) := (rotate f (a * exp X)).val
  suffices h : Joint (fun X z => (F X z, leftD (F X) z)) from h.smooth (band G T)
  intro z
  have key : ContDiff ℝ ∞ (Function.uncurry
      (fun p : LieAlg (TimeGroup G) × LieAlg (TimeGroup G) =>
        fun Y => F p.1 (z * exp p.2 * exp Y))) := by
    rw [contDiff_iff_contDiffAt]
    intro u
    apply f.property.1.comp_plotAt
    have ha := (plotAt_coord (n := ∞) a _).comp (y := u) contDiffAt_fst.fst
    exact (ha.mul (((plotAt_coord z _).comp contDiffAt_fst.snd).mul
      (plotAt_exp.comp contDiffAt_snd))).mul ha.inv
  apply ContDiff.prodMk
  · simpa [Function.comp_def,Function.uncurry]
      using key.comp (contDiff_id.prodMk (contDiff_const (c := 0)))
  · exact key.fderiv contDiff_const le_rfl

end Jet


private lemma extend {E : Type} [AddCommGroup E] [Module ℂ E]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (j : E →ₗ[ℂ] V) (hi : Function.Injective j)
    (f : E →ₗ[ℂ] ℂ) (C : ℝ) (h : ∀ x, 0 < ‖j x‖ → ‖f x‖ ≤ C * ‖j x‖) :
    ∃ L : V →L[ℂ] ℂ, ∀ x, L (j x) = f x := by
  let e := LinearEquiv.ofInjective _ hi
  let g := f.comp e.symm.toLinearMap
  have he (x) : g (e x) = f x := congrArg f (e.symm_apply_apply x)
  have hg : ∀ v, ‖g v‖ ≤ C * ‖v‖ := by
    intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [he]
    change ‖f x‖ ≤ C * ‖j x‖
    by_cases hx : x = 0
    · simp [hx]
    exact h x (norm_pos_iff.mpr (fun a => hx (hi (a.trans (map_zero _).symm))))
  obtain ⟨L,hL,-⟩ := exists_extension_norm_eq _ (g.mkContinuous C hg)
  exact ⟨L, fun x => (hL (e x)).trans (he x)⟩

open FundamentalCurve

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [Wave K]
    [WaveContact K]
    [Wave.Tails K] [LocalReg K] (q : LieQuotient K) (x : PlacePt K)



private lemma smooth_aux (T : ℝ) (f : tests q.G T) :
    Smooth (fun a => bar x (lift q (rotate f a).val)) := by
  have hr g := (diag (test q (tests_test (T := T) g))).1 x
  let ℓ : tests q.G T →ₗ[ℂ] ℂ :=
    { toFun := fun g => bar x (lift q g.val)
      map_add' := fun g h => (hr g).bar_add (hr h)
      map_smul' := fun c g => (hr g).bar_clm
        ((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ) }
  obtain ⟨C,_,h⟩ := bounded q T
  obtain ⟨L,hL⟩ := extend
    (V := C(band q.G T, ℂ × (LieAlg (TimeGroup q.G) →L[ℝ] ℂ)))
    (jets q.G T) jets_inj ℓ C (fun g hg =>
    h _ (tests_test g) g.property.2 _ hg (jets_bound g) x)
  change Smooth (fun a => ℓ (rotate f a))
  simp_rw [← hL]
  exact (spin f).clm (L.restrictScalars ℝ)


/-- Smoothness in the conjugator, factoring through the level of the profile. -/
theorem smooth_orbit (f : TimeGroup q.G → ℂ) (hf : IsGroupTest f) :
    ∃ F : TimeGroup q.G → ℂ, Smooth F ∧
      ∀ a, bar (a • x) (lift q f) = F (TimeGroup.map q.proj a) := by
  obtain ⟨T,w⟩ := (show Nuc.Test f from ⟨hf.smooth.continuous,hf.hasCompactSupport⟩).box
  let g : tests q.G T := ⟨f,hf.smooth,w⟩
  refine ⟨_, smooth_aux q x T g, fun a => ?_⟩
  rw [orbit]
  apply congrArg (bar x)
  funext z
  change f (TimeGroup.map q.proj _) = _
  rw [map_mul,map_mul,map_inv]
  rfl

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom
