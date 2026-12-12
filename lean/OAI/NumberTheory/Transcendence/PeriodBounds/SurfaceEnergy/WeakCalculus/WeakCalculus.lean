module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.DirichletIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Basic weak calculus in the plane

`Fine` scalars: a convenient regular class of functions with locally
square-integrable derivatives, also usable weakly. In particular the
definition is local.

* Auxiliary locally finite-energy condition: `Rough`.
* `Rough.fine`: weak derivative test by vanishing of total derivative.
* `patches` / `planePatches`: function induction to localize tests.
* Basic operations and `Fine.localize`.
* Mollification and `Fine.wedge`: vanishing wedge integral.
* `weyl`: deduce analyticity from `Fine` components + a.e. abstract CR.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology TopologicalSpace

open scoped ContDiff

variable {u v φ : ℂ → ℝ} {s t K : Set ℂ}

structure Rough (u : ℂ → ℝ) (s : Set ℂ) : Prop where
  cont : ContinuousOn u s
  diff : ∀ᵐ z ∂volume.restrict s, DifferentiableAt ℝ u z
  sq : LocallyIntegrableOn (fun z => ‖fderiv ℝ u z‖ ^ 2) s

lemma Fine.rough (h : Fine u s) : Rough u s := ⟨h.continuous, h.diff, h.sq⟩

-- Tiny adaptation of MeshCosts.ae_here (`PeriodBounds.SurfaceEnergy.MeshCosts.GlobalDensity`), to keep cone small.
-- Compare the general-purpose `ae_local` in PeriodRelations.P7.PBRationalPush;
-- we just need a routine application of countable subcover.
lemma ae_patches {p : ℂ → Prop}
    (h : ∀ z ∈ s, ∃ t ∈ 𝓝 z, ∀ᵐ w ∂volume.restrict t, p w) :
    ∀ᵐ w ∂volume.restrict s, p w := by
  choose t ht hp using fun z : s => h z z.2
  obtain ⟨c, hc, e⟩ := isOpen_iUnion_countable (fun z => interior (t z)) (fun _ => isOpen_interior)
  have sub : s ⊆ ⋃ z ∈ c, interior (t z) := by
    rw [e]
    exact fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.mpr (ht ⟨z, hz⟩)⟩
  exact ae_mono (Measure.restrict_mono sub le_rfl)
    ((ae_restrict_biUnion_iff _ hc p).mpr fun z _ =>
      ae_restrict_of_ae_restrict_of_subset interior_subset (hp z))

namespace Rough

lemma mono (h : Rough u s) (ht : t ⊆ s) : Rough u t :=
  ⟨h.cont.mono ht, ae_restrict_of_ae_restrict_of_subset ht h.diff, h.sq.mono_set ht⟩

lemma localize (h : ∀ z ∈ s, ∃ t ∈ 𝓝 z, Rough u t) : Rough u s := by
  constructor
  · intro z hz
    obtain ⟨_, ht, hu⟩ := h z hz
    exact (hu.cont.continuousAt ht).continuousWithinAt
  · exact ae_patches fun z hz =>
      let ⟨_, ht, hu⟩ := h z hz
      ⟨_, ht, hu.diff⟩
  · intro z hz
    obtain ⟨_, ht, hu⟩ := h z hz
    obtain ⟨k, hk, hki⟩ := hu.sq z (mem_of_mem_nhds ht)
    rw [nhdsWithin_eq_nhds.mpr ht] at hk
    exact ⟨k, nhdsWithin_le_nhds hk, hki⟩

lemma congr (h : Rough u s) (hs : IsOpen s) (hv : EqOn v u s) : Rough v s := by
  have E z hz : v =ᶠ[𝓝 z] u := hv.eventuallyEq_of_mem (hs.mem_nhds hz)
  refine ⟨h.cont.congr hv, ?_, h.sq.congr ?_⟩
  · filter_upwards [ae_restrict_mem hs.measurableSet, h.diff] with z hz hzu
    exact hzu.congr_of_eventuallyEq (E z hz)
  · filter_upwards [ae_restrict_mem hs.measurableSet] with z hz
    rw [(E z hz).fderiv_eq]

lemma mem (h : Rough u s) (hk : IsCompact K) (hs : K ⊆ s) :
    MemLp (fderiv ℝ u) 2 (volume.restrict K) :=
  (memLp_two_iff_integrable_sq_norm (measurable_fderiv ℝ u).aestronglyMeasurable).mpr
    (h.sq.integrableOn_compact_subset hs hk)

lemma app (h : Rough u s) (hk : IsCompact K) (hs : K ⊆ s) (a : ℂ) :
    MemLp (fun z => fderiv ℝ u z a) 2 (volume.restrict K) :=
  (ContinuousLinearMap.apply ℝ ℝ a).comp_memLp' (h.mem hk hs)

lemma loc (h : Rough u s) (hs : IsOpen s) : LocallyIntegrableOn (fderiv ℝ u) s := by
  rw [locallyIntegrableOn_iff hs.isLocallyClosed]
  intro K sub hk
  have : Fact (volume K < ⊤) := ⟨hk.measure_lt_top⟩
  exact (h.mem hk sub).integrable (by norm_num)

lemma build (hs : IsOpen s) (hc : ContinuousOn u s)
    (hd : ∀ᵐ z ∂volume.restrict s, DifferentiableAt ℝ u z)
    (hm : ∀ K, IsCompact K → K ⊆ s → MemLp (fderiv ℝ u) 2 (volume.restrict K)) :
    Rough u s := by
  refine ⟨hc, hd, (locallyIntegrableOn_iff hs.isLocallyClosed).mpr fun K sub hk => ?_⟩
  exact (memLp_two_iff_integrable_sq_norm (hm K hk sub).aestronglyMeasurable).mp (hm K hk sub)

-- wrapper to reduce elaboration cost (on continuous linear maps)
private lemma nadd {F : Type} [NormedAddCommGroup F] {f g : ℂ → F}
    (h : MemLp f 2 (volume.restrict K)) (k : MemLp g 2 (volume.restrict K)) :
    MemLp (f + g) 2 (volume.restrict K) :=
  h.add k

lemma add (h : Rough u s) (g : Rough v s) (hs : IsOpen s) : Rough (u + v) s := by
  refine build hs (h.cont.add g.cont) ?_ ?_
  · filter_upwards [h.diff, g.diff] with z hz hz' using hz.add hz'
  intro K hk sub
  refine (nadd (h.mem hk sub) (g.mem hk sub)).ae_eq ?_
  apply ae_restrict_of_ae_restrict_of_subset sub
  filter_upwards [h.diff, g.diff] with z hz hz'
  rw [Pi.add_apply, fderiv_add hz hz']

lemma mem_top (h : Rough u s) (hk : IsCompact K) (hs : K ⊆ s) :
    MemLp u ⊤ (volume.restrict K) := by
  obtain ⟨b, hb⟩ := hk.exists_bound_of_continuousOn (h.cont.mono hs)
  have : Fact (volume K < ⊤) := ⟨hk.measure_lt_top⟩
  exact MemLp.of_bound ((h.cont.mono hs).aestronglyMeasurable hk.measurableSet)
    b ((ae_restrict_mem hk.measurableSet).mono hb)

lemma mul (h : Rough u s) (g : Rough v s) (hs : IsOpen s) : Rough (u * v) s := by
  refine build hs (h.cont.mul g.cont) ?_ ?_
  · filter_upwards [h.diff, g.diff] with z hz hz' using hz.mul hz'
  intro K hk sub
  refine (nadd ((h.mem_top hk sub).smul (g.mem hk sub))
    ((g.mem_top hk sub).smul (h.mem hk sub))).ae_eq ?_
  apply ae_restrict_of_ae_restrict_of_subset sub
  filter_upwards [h.diff, g.diff] with z hz hz' using (fderiv_mul hz hz').symm

lemma smooth (hs : IsOpen s) (h : ContDiffOn ℝ 1 u s) : Rough u s := by
  refine ⟨h.continuousOn, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hs.measurableSet] with z hz
    exact (h.contDiffAt (hs.mem_nhds hz)).differentiableAt one_ne_zero
  · exact ((h.continuousOn_fderiv_of_isOpen hs le_rfl).norm.pow 2).locallyIntegrableOn
      hs.measurableSet

end Rough

structure Probe (φ : ℂ → ℝ) (s : Set ℂ) : Prop where
  c : ContDiff ℝ 1 φ
  k : HasCompactSupport φ
  sub : tsupport φ ⊆ s

lemma Probe.mul (hp : Probe φ s) (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s) :
    Probe (φ * u) s := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, hp.k.mul_right,
    tsupport_mul_subset_left.trans hp.sub⟩
  by_cases hz : z ∈ tsupport φ
  · exact hp.c.contDiffAt.mul (hu.contDiffAt (hs.mem_nhds (hp.sub hz)))
  · refine contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
    simp [hw]

lemma Probe.mono (hp : Probe φ s) (st : s ⊆ t) : Probe φ t :=
  ⟨hp.c, hp.k, hp.sub.trans st⟩

lemma Probe.zero : Probe 0 s :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

lemma Probe.out (hp : Probe φ s) {z : ℂ} (hz : z ∉ s) :
    φ =ᶠ[𝓝 z] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hp.sub h))

lemma Rough.probe (hu : Rough u s) (hs : IsOpen s) (hp : Probe φ s) :
    Rough (u * φ) univ := by
  apply localize
  intro z _
  by_cases hz : z ∈ s
  · exact ⟨_, hs.mem_nhds hz, hu.mul (smooth hs hp.c.contDiffOn) hs⟩
  · obtain ⟨t, ht, ho, hz⟩ := mem_nhds_iff.mp (hp.out hz)
    refine ⟨_, ho.mem_nhds hz, (smooth ho (contDiffOn_const (c := (0:ℝ)))).congr ho ?_⟩
    exact fun w hw => by rw [Pi.mul_apply, show φ w = 0 from ht hw, mul_zero]

lemma integrable_of_tsupport {f : ℂ → ℝ}
    (hf : LocallyIntegrableOn f s)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ s) : Integrable f :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
    (hf.integrableOn_compact_subset hs hk)

lemma Rough.integrable (hu : Rough u univ) (hk : HasCompactSupport u) :
    Integrable u :=
  (continuousOn_univ.mp hu.cont).integrable_of_hasCompactSupport hk

lemma Rough.loc_app (hu : Rough u s) (hs : IsOpen s) (a : ℂ) :
    LocallyIntegrableOn (fun z => fderiv ℝ u z a) s :=
  (ContinuousLinearMap.apply ℝ ℝ a).locallyIntegrableOn_comp (hu.loc hs)

lemma Rough.integrable_d (hu : Rough u univ) (hk : HasCompactSupport u) (a : ℂ) :
    Integrable (fun z => fderiv ℝ u z a) :=
  integrable_of_tsupport (hu.loc_app isOpen_univ a) (hk.fderiv_apply ℝ a) (subset_univ _)

lemma Rough.pair (hu : Rough u s) (hs : IsOpen s) (hp : Probe φ s) (a : ℂ) :
    Integrable (fun z => fderiv ℝ u z a * φ z) ∧ Integrable (fun z => u z * fderiv ℝ φ z a) := by
  constructor
  · exact integrable_of_tsupport ((hu.loc_app hs a).mul_continuousOn
      hp.c.continuous.continuousOn hs.isLocallyClosed)
      hp.k.mul_left (tsupport_mul_subset_right.trans hp.sub)
  · have c := (hp.c.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := a))
    exact integrable_of_tsupport ((hu.cont.mul c.continuousOn).locallyIntegrableOn hs.measurableSet)
      (hp.k.fderiv_apply ℝ a).mul_left (tsupport_mul_subset_right.trans
        ((tsupport_fderiv_apply_subset ℝ a).trans hp.sub))

structure Stays (u : ℂ → ℝ) : Prop where
  rough : Rough u univ
  compact : HasCompactSupport u
  integral (a : ℂ) : (∫ z, fderiv ℝ u z a) = 0

lemma Stays.zero : Stays 0 :=
  ⟨.smooth isOpen_univ contDiffOn_const, HasCompactSupport.zero, by simp⟩

lemma Stays.add (hu : Stays u) (hv : Stays v) : Stays (u + v) := by
  refine ⟨hu.rough.add hv.rough isOpen_univ, hu.compact.add hv.compact, fun a => ?_⟩
  trans (∫ z, fderiv ℝ u z a + fderiv ℝ v z a)
  · apply integral_congr_ae
    rw [← Measure.restrict_univ (μ := volume)]
    filter_upwards [hu.rough.diff, hv.rough.diff] with z h h'
    rw [fderiv_add h h', add_apply]
  rw [integral_add (hu.rough.integrable_d hu.compact a)
    (hv.rough.integrable_d hv.compact a), hu.integral, hv.integral, add_zero]

lemma Rough.stays_iff (hu : Rough u s) (hs : IsOpen s) (hp : Probe φ s) :
    Stays (u * φ) ↔ ∀ a, (∫ z, fderiv ℝ u z a * φ z) = -∫ z, u z * fderiv ℝ φ z a := by
  have e (a : ℂ) : (∫ z, fderiv ℝ u z a * φ z) = - ∫ z, u z * fderiv ℝ φ z a ↔
      (∫ z, fderiv ℝ (u * φ) z a) = 0 := by
    obtain ⟨i, j⟩ := hu.pair hs hp a
    rw [eq_neg_iff_add_eq_zero, ← integral_add i j]
    refine iff_of_eq (congrArg (· = 0) (integral_congr_ae ?_))
    filter_upwards [(ae_restrict_iff' hs.measurableSet).mp hu.diff] with z hz
    by_cases h : z ∈ s
    · rw [fderiv_mul (hz h) (hp.c.differentiable one_ne_zero z)]
      simp [mul_comm, add_comm]
    · have hφ := hp.out h
      have h' : u * φ =ᶠ[𝓝 z] 0 := by
        simpa using (EventuallyEq.refl _ u).mul hφ
      rw [h'.fderiv_eq, hφ.fderiv_eq, hφ.self_of_nhds]
      simp
  simp_rw [e]
  exact ⟨Stays.integral, fun h => ⟨hu.probe hs hp, hp.k.mul_left, h⟩⟩

lemma Rough.fine (hu : Rough u s) (hs : IsOpen s)
    (h : ∀ φ, Probe φ s → Stays (u * φ)) : Fine u s :=
  ⟨hu.cont, hu.diff, hu.sq, fun a φ c k t => (hu.stays_iff hs ⟨c, k, t⟩).mp (h φ ⟨c, k, t⟩) a⟩

lemma Fine.stays (hu : Fine u s) (hs : IsOpen s) (hp : Probe φ s) : Stays (u * φ) :=
  (hu.rough.stays_iff hs hp).mpr (fun a => hu.ibp a φ hp.c hp.k hp.sub)

open scoped Manifold in
lemma cutoff (hs : IsOpen s) (hk : IsCompact K) (sub : K ⊆ s) :
    ∃ f : ℂ → ℝ, Probe f s ∧ ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc 0 1) ∧ f =ᶠ[𝓝ˢ K] 1 := by
  obtain ⟨L, hL, hKL, hLs⟩ := exists_compact_between hk hs sub
  obtain ⟨f, e, h, r⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ, ℂ) hk.isClosed hKL
  have c := contMDiff_iff_contDiff.mp f.contMDiff
  have sl : tsupport f ⊆ L := closure_minimal
    (fun x hx => by_contra fun n => hx (h x n)) hL.isClosed
  exact ⟨_, ⟨c.of_le (by simp), hL.of_isClosed_subset (isClosed_tsupport _) sl, sl.trans hLs⟩,
    c, r, e⟩

/-- Compactly supported function induction: if at each point of `tsupport f` we can
cut off a good piece there, we can prove the desired additive property globally.
Compare e.g. pullback induction in PeriodRelations.Four.LipIntJetStokes (likewise uses
pointwise "killing"). -/
lemma patches {X : Type} [TopologicalSpace X]
    (A P : (X → ℝ) → Prop)
    {f : X → ℝ} (hf : A f) (hk : HasCompactSupport f)
    (zero : A 0 → P 0)
    (add : ∀ u v, A u → A v → P u → P v → P (u + v))
    (cut : ∀ x ∈ tsupport f, ∃ b : X → ℝ, b =ᶠ[𝓝 x] 1 ∧ ∀ u, A u →
      A (u * b) ∧ P (u * b) ∧ A (u * (1 - b))) :
    P f := by
  let Q (t : Set X) := ∀ u, A u → ∃ v, A v ∧ tsupport v ⊆ tsupport u \ t ∧ (P v → P u)
  suffices Q (tsupport f) by
    obtain ⟨v, hv, hvs, h⟩ := this f hf
    apply h
    have vz : v = 0 := funext fun x =>
      image_eq_zero_of_notMem_tsupport (fun hx => (hvs hx).2 (hvs hx).1)
    subst v
    exact zero hv
  refine hk.induction_on (p := Q) ?_ ?_ ?_ ?_
  · exact fun u hu => ⟨u, hu, by simp, id⟩
  · intro s t sub ih u hu
    obtain ⟨v, hv, hvs, h⟩ := ih u hu
    exact ⟨v, hv, hvs.trans (sdiff_subset_sdiff_right sub), h⟩
  · intro s t hs ht u hu
    obtain ⟨v, hv, hvs, h⟩ := hs u hu
    obtain ⟨w, hw, hwt, h'⟩ := ht v hv
    refine ⟨w, hw, ?_, fun p => h (h' p)⟩
    exact fun x hx =>
      let ⟨xu, n⟩ := hvs (hwt hx).1
      ⟨xu, not_or.mpr ⟨n, (hwt hx).2⟩⟩
  · intro x hx
    obtain ⟨b, e, hb⟩ := cut x hx
    have n : x ∉ tsupport (1 - b) :=
      notMem_tsupport_iff_eventuallyEq.mpr (e.mono fun y hy => sub_eq_zero.mpr hy.symm)
    refine ⟨_, nhdsWithin_le_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds n),
      fun u hu => ?_⟩
    obtain ⟨a, p, c⟩ := hb u hu
    refine ⟨_, c, ?_, fun w => ?_⟩
    · rw [sdiff_compl]
      exact subset_inter tsupport_mul_subset_left tsupport_mul_subset_right
    · rw [show u = u * b + u * (1 - b) by rw [← mul_add]; simp]
      exact add _ _ a c p w

lemma planePatches (A P : (ℂ → ℝ) → Prop)
    (hu : A u) (hk : HasCompactSupport u)
    (zero : A 0 → P 0)
    (add : ∀ v w, A v → A w → P v → P w → P (v + w))
    (mul : ∀ v b, A v → ContDiff ℝ ∞ b → (∀ x, b x ∈ Icc 0 1) → A (v * b))
    (small : ∀ x ∈ tsupport u, ∃ t ∈ 𝓝 x, ∀ v, A v → tsupport v ⊆ t → P v) :
    P u := by
  refine patches A P hu hk zero add fun x hx => ?_
  obtain ⟨t, ht, H⟩ := small x hx
  obtain ⟨f, p, c, r, e⟩ := cutoff isOpen_interior isCompact_singleton
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr ht))
  refine ⟨_, by simpa using e, fun v hv => ?_⟩
  have a := mul v f hv c r
  exact ⟨a, H _ a (tsupport_mul_subset_right.trans (p.sub.trans interior_subset)),
    mul _ _ hv (contDiff_const.sub c) (fun y => ⟨sub_nonneg.mpr (r y).2,
      sub_le_self _ (r y).1⟩)⟩

namespace Fine

lemma mono (hu : Fine u s) (sub : t ⊆ s) : Fine u t :=
  let h := hu.rough.mono sub
  ⟨h.cont, h.diff, h.sq, fun a φ c k p => hu.ibp a φ c k (p.trans sub)⟩

lemma localize (hs : IsOpen s) (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, Fine u t) : Fine u s := by
  have g := Rough.localize fun x hx =>
    let ⟨t, ht, f⟩ := h x hx
    ⟨t, ht, f.rough⟩
  refine g.fine hs fun φ hp =>
    planePatches (fun ψ => Probe ψ s) (fun ψ => Stays (u * ψ)) hp hp.k ?_ ?_ ?_ ?_
  · rw [mul_zero]
    exact fun _ => .zero
  · intro v w _ _ p q
    rw [mul_add]
    exact p.add q
  · exact fun _ _ v c _ => v.mul hs (c.of_le (by simp)).contDiffOn
  · intro x hx
    obtain ⟨t, ht, f⟩ := h x (hp.sub hx)
    exact ⟨_, interior_mem_nhds.mpr ht, fun _ i sub =>
      (f.mono interior_subset).stays isOpen_interior ⟨i.c, i.k, sub⟩⟩

lemma congr (hu : Fine u s) (hs : IsOpen s) (hv : EqOn v u s) : Fine v s := by
  refine (hu.rough.congr hs hv).fine hs fun φ hp => ?_
  have : v * φ = u * φ := by
    ext x
    by_cases hx : x ∈ s
    · exact congrArg (· * _) (hv hx)
    · simp [(hp.out hx).self_of_nhds]
  rw [this]
  exact hu.stays hs hp

lemma zero : Fine 0 s := by
  apply mono _ (subset_univ _)
  refine (Rough.smooth (u := 0) isOpen_univ contDiffOn_const).fine isOpen_univ fun _ _ => ?_
  rw [zero_mul]
  exact .zero

lemma add (hu : Fine u s) (hv : Fine v s) (hs : IsOpen s) : Fine (u + v) s := by
  refine (hu.rough.add hv.rough hs).fine hs fun φ hp => ?_
  rw [add_mul]
  exact (hu.stays hs hp).add (hv.stays hs hp)

lemma mul (hu : Fine u s) (hs : IsOpen s) (hv : ContDiffOn ℝ 1 v s) : Fine (u * v) s := by
  refine (hu.rough.mul (.smooth hs hv) hs).fine hs fun φ hp => ?_
  rw [mul_assoc, mul_comm v]
  exact hu.stays hs (hp.mul hs hv)

lemma neg (hu : Fine u s) (hs : IsOpen s) : Fine (-u) s := by
  simpa using hu.mul hs (v := -1) (contDiffOn_const (c := (-1:ℝ)))

lemma sub (hu : Fine u s) (hv : Fine v s) (hs : IsOpen s) : Fine (u - v) s := by
  rw [sub_eq_add_neg]
  exact hu.add (hv.neg hs) hs

lemma extend (hu : Fine u s) (hs : IsOpen s) (h : tsupport u ⊆ s) : Fine u univ := by
  apply localize isOpen_univ
  intro x _
  by_cases hx : x ∈ s
  · exact ⟨_, hs.mem_nhds hx, hu⟩
  · have o := (isClosed_tsupport u).isOpen_compl
    exact ⟨_, o.mem_nhds (fun i => hx (h i)), zero.congr o
      (fun _ hz => image_eq_zero_of_notMem_tsupport hz)⟩

lemma probe (hu : Fine u s) (hs : IsOpen s) (hp : Probe φ s) : Fine (u * φ) univ :=
  (hu.mul hs hp.c.contDiffOn).extend hs (tsupport_mul_subset_right.trans hp.sub)

lemma compact (hu : Fine u s) (hs : IsOpen s) (hk : HasCompactSupport u)
    (h : tsupport u ⊆ s) : Stays u := by
  obtain ⟨b, p, _, _, e⟩ := cutoff hs hk h
  have eq : u * b = u := by
    ext x
    rw [Pi.mul_apply]
    by_cases hx : x ∈ tsupport u
    · rw [e.self_of_nhdsSet hx, Pi.one_apply, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  exact eq ▸ hu.stays hs p

end Fine

/-! ## Weak wedge integral

For two `Fine` functions, one compactly supported,
`∫ D₁u D₂v = ∫ D₂u D₁v`.
Compare Arcs.Gap.Div for the smooth case. We first reduce to the case
both are compactly supported. The integrals are continuous in a
translation parameter, so we may integrate against a test; thus one
factor is mollified. Now proceed by IBP and symmetry as in the smooth case.
-/

open ContinuousLinearMap

@[expose] def smooth (φ u : ℂ → ℝ) (x : ℂ) : ℝ := ∫ y, u y * φ (x - y)

local notation "mm" => ContinuousLinearMap.mul ℝ ℝ

lemma smooth_flip (x : ℂ) : smooth φ u x = ∫ y, φ y * u (x - y) := by
  change convolution u φ mm volume x = _
  rw [← convolution_flip]
  change (∫ y, u (x - y) * φ y) = _
  simp_rw [mul_comm _ (φ _)]

lemma Fine.D_smooth (hu : Fine u univ) (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (x a : ℂ) :
    fderiv ℝ (smooth φ u) x a = smooth φ (fun y => fderiv ℝ u y a) x := by
  have loc : LocallyIntegrable u :=
    (continuousOn_univ.mp hu.continuous).locallyIntegrable
  calc
    _ = ∫ y, u y * fderiv ℝ φ (x - y) a := by
      change fderiv ℝ (convolution u φ mm volume) x a = _
      rw [(hk.hasFDerivAt_convolution_right mm loc hc x).fderiv, convolution_def]
      rw [integral_apply]
      · rfl
      · exact (hk.fderiv ℝ).convolutionExists_right (precompR ℂ mm) loc
          (hc.continuous_fderiv one_ne_zero) x
    _ = _ := by
      unfold smooth
      rw [hu.ibp a (fun y => φ (x - y)) (hc.comp (contDiff_const.sub contDiff_id))
        (hk.comp_homeomorph (Homeomorph.subLeft x)) (subset_univ _), ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change u y * _ = -(u y * fderiv ℝ (φ ∘ (x - ·)) y a)
      rw [((hc.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
        ((hasFDerivAt_id _).const_sub x)).fderiv]
      simp

private lemma continuous_corr (h : MemLp u 2 volume) (k : MemLp v 2 volume) :
    Continuous (fun z => ∫ x, u x * v (x - z)) := by
  let t : ℂ → C(ℂ, ℂ) := fun z => ⟨(· - z), continuous_id.sub continuous_const⟩
  have c : Continuous t :=
    ContinuousMap.continuous_of_continuous_uncurry t (continuous_snd.sub continuous_fst)
  have p z : MeasurePreserving (t z) volume volume := measurePreserving_sub_right _ z
  have f := (continuous_const (y := k.toLp v)).compMeasurePreservingLp c p (by norm_num)
  have q := (continuous_const (y := h.toLp u)).inner (𝕜 := ℝ) f
  refine q.congr fun z => ?_
  rw [L2.inner_def]
  have a := (Lp.coeFn_compMeasurePreserving (k.toLp v) (p z)).trans
    (k.coeFn_toLp.comp_tendsto ((p z).quasiMeasurePreserving.tendsto_ae))
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp, a] with x hx hx'
  rw [hx, hx', real_inner_comm]
  exact rfl

private lemma corr_test (hu : Integrable u) (hv : Integrable v) (hc : Continuous φ)
    (hk : HasCompactSupport φ) :
    (∫ z, φ z * ∫ x, u x * v (x - z)) = ∫ x, u x * smooth φ v x := by
  have i : Integrable (Function.uncurry (fun x z => φ z * (u x * v (x - z))))
      (volume.prod volume) := by
    have p : MeasurePreserving (fun x : ℂ × ℂ => (x.1, x.1 - x.2))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product (g := fun x z => x - z)
        (measurable_fst.sub measurable_snd)
        (Eventually.of_forall fun x => (Measure.measurePreserving_sub_left _ x).map_eq)
    obtain ⟨C, hC⟩ := hk.exists_bound_of_continuous hc
    exact (p.integrable_comp_of_integrable (hu.mul_prod hv)).bdd_mul
      (hc.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun x => hC x.2)
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap i]
  simp_rw [mul_left_comm (φ _), integral_const_mul, smooth_flip]

-- As in Supp.exchange in Arcs.Gap.Div.
private lemma exchange_smooth (hu : Fine u univ) (hc : ContDiff ℝ ∞ v)
    (hk : HasCompactSupport v) (a b : ℂ) :
    (∫ x, fderiv ℝ u x a * fderiv ℝ v x b) =
     ∫ x, fderiv ℝ u x b * fderiv ℝ v x a := by
  have c := hc.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
  have h (a b : ℂ) : (∫ x, fderiv ℝ u x a * fderiv ℝ v x b) =
      -∫ x, u x * fderiv ℝ (fderiv ℝ v) x a b := by
    rw [hu.ibp _ _ (c.clm_apply contDiff_const) (hk.fderiv_apply ℝ b) (subset_univ _)]
    simp_rw [fun x => fderiv_clm_apply (c.differentiable one_ne_zero x) (differentiableAt_const b)]
    simp
  rw [h, h]
  simp_rw [fun x => (hc.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp) a b]

lemma Rough.app_global (hu : Rough u univ) (hk : HasCompactSupport u) (a : ℂ) :
    MemLp (fun x => fderiv ℝ u x a) 2 volume := by
  have := (memLp_indicator_iff_restrict hk.measurableSet).mpr (hu.app hk (subset_univ _) a)
  rwa [indicator_eq_self.2 ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ a))] at this

private lemma exchange_global (hu : Fine u univ) (hv : Fine v univ)
    (hk : HasCompactSupport u) (hl : HasCompactSupport v) (a b : ℂ) :
    (∫ x, fderiv ℝ u x a * fderiv ℝ v x b) =
     ∫ x, fderiv ℝ u x b * fderiv ℝ v x a := by
  let f (a b z : ℂ) := ∫ x, fderiv ℝ u x a * fderiv ℝ v (x - z) b
  have c (a b : ℂ) : Continuous (f a b) :=
    continuous_corr (hu.rough.app_global hk a) (hv.rough.app_global hl b)
  suffices f a b = f b a by simpa only [f, sub_zero] using congrFun this 0
  refine ((c a b).ae_eq_iff_eq volume (c b a)).mp
    (ae_eq_of_integral_contDiff_smul_eq (c a b).locallyIntegrable
      (c b a).locallyIntegrable fun φ hφ k => ?_)
  have r (a b : ℂ) : (∫ z, φ z • f a b z) =
      ∫ x, fderiv ℝ u x a * fderiv ℝ (smooth φ v) x b := by
    simp_rw [fun x => hv.D_smooth (hφ.of_le (by simp)) k x b]
    exact corr_test (hu.rough.integrable_d hk a) (hv.rough.integrable_d hl b) hφ.continuous k
  rw [r, r]
  exact exchange_smooth hu
    (k.contDiff_convolution_right mm (continuousOn_univ.mp hv.continuous).locallyIntegrable hφ)
    (hl.convolution mm k) a b

/-- Vanishing wedge integral. Here u vanishes off K in s. -/
lemma Fine.wedge (hu : Fine u s) (hv : Fine v s) (hs : IsOpen s)
    (hk : IsCompact K) (sub : K ⊆ s) (hz : EqOn u 0 (s \ K)) (a b : ℂ) :
    (∫ x in s, fderiv ℝ u x a * fderiv ℝ v x b -
      fderiv ℝ u x b * fderiv ℝ v x a) = 0 := by
  obtain ⟨p, hp, _, _, e⟩ := cutoff hs hk sub
  have ux := hu.probe hs hp
  have vx := hv.probe hs hp
  have uk : HasCompactSupport (u * p) := hp.k.mul_left
  have vk : HasCompactSupport (v * p) := hp.k.mul_left
  trans (∫ x, fderiv ℝ (u * p) x a * fderiv ℝ (v * p) x b -
      fderiv ℝ (u * p) x b * fderiv ℝ (v * p) x a)
  · rw [← integral_indicator hs.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      by_cases h : x ∈ K
      · have m (w : ℂ → ℝ) : w * p =ᶠ[𝓝 x] w := by
          simpa using (EventuallyEq.refl _ w).mul (e.filter_mono (nhds_le_nhdsSet h))
        simp only [(m u).fderiv_eq, (m v).fderiv_eq]
      · have n : u =ᶠ[𝓝 x] 0 :=
          hz.eventuallyEq_of_mem ((hs.sdiff hk.isClosed).mem_nhds ⟨hx, h⟩)
        have n' : u * p =ᶠ[𝓝 x] 0 := by simpa using n.mul (EventuallyEq.refl _ p)
        simp [n.fderiv_eq, n'.fderiv_eq]
    · rw [indicator_of_notMem hx]
      have n : u * p =ᶠ[𝓝 x] 0 := by simpa using (EventuallyEq.refl _ u).mul (hp.out hx)
      simp [n.fderiv_eq]
  · have i (a b) : Integrable (fun x => fderiv ℝ (u * p) x a * fderiv ℝ (v * p) x b) :=
      (ux.rough.app_global uk a).integrable_mul (vx.rough.app_global vk b)
    rw [integral_sub (i a b) (i b a), exchange_global ux vx uk vk a b, sub_self]

/-! ## Weyl lemma for Cauchy-Riemann -/
section
open Complex Metric

private lemma cr {x : ℂ} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℂ (fun y => mk (u y) (v y)) x ↔
    fderiv ℝ u x I = -fderiv ℝ v x 1 ∧ fderiv ℝ v x I = fderiv ℝ u x 1 := by
  have d := equivRealProdCLM.symm.hasFDerivAt.comp x (hu.hasFDerivAt.prodMk hv.hasFDerivAt)
  change HasFDerivAt (fun y => mk (u y) (v y)) _ x at d
  rw [differentiableAt_complex_iff_differentiableAt_real, d.fderiv,
    and_iff_right d.differentiableAt]
  change mk (fderiv ℝ u x I) (fderiv ℝ v x I) =
    I * mk (fderiv ℝ u x 1) (fderiv ℝ v x 1) ↔ _
  rw [Complex.ext_iff]
  simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add]

private lemma smooth_diff (hu : Fine u univ) (hc : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (x : ℂ) : DifferentiableAt ℝ (smooth φ u) x :=
  (hk.hasFDerivAt_convolution_right mm
    (continuousOn_univ.mp hu.continuous).locallyIntegrable hc x).differentiableAt

private lemma smooth_lim {ψ : ℕ → ContDiffBump (0 : ℂ)}
    (hψ : Tendsto (fun n => (ψ n).rOut) atTop (𝓝 0)) (hu : Continuous u) (hv : Continuous v) :
    TendstoLocallyUniformly (fun n x => mk (smooth ((ψ n).normed volume) u x)
      (smooth ((ψ n).normed volume) v x)) (fun x => mk (u x) (v x)) atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun x => ?_
  have H (w : ℂ → ℝ) (hw : Continuous w) :
      Tendsto (fun p : ℕ × ℂ => smooth ((ψ p.1).normed volume) w p.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (w x)) := by
    have eq (φ : ℂ → ℝ) (z : ℂ) :
        smooth φ w z = convolution φ w (lsmul ℝ ℝ) volume z := smooth_flip z
    simp_rw [eq]
    exact ContDiffBump.convolution_tendsto_right (k := Prod.snd) (x₀ := x)
      (μ := volume) (l := atTop ×ˢ 𝓝 x)
      (g := fun _ => w) (φ := fun p => ψ p.1)
      (hψ.comp tendsto_fst)
      (Eventually.of_forall fun _ => hw.aestronglyMeasurable)
      ((hw.tendsto x).comp tendsto_snd) tendsto_snd
  have c := equivRealProdCLM.symm.continuous.tendsto (u x, v x)
  have c₁ := c.comp (((hu.tendsto x).prodMk_nhds (hv.tendsto x)).comp
    (tendsto_snd (f := (atTop : Filter ℕ))))
  have c₂ := c.comp ((H u hu).prodMk_nhds (H v hv))
  exact (c₁.prodMk_nhds c₂).mono_right (nhds_le_uniformity _)

private lemma weyl_ball (hu : Fine u univ) (hv : Fine v univ) {x : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ᵐ y, y ∈ ball x r →
      fderiv ℝ u y I = -fderiv ℝ v y 1 ∧ fderiv ℝ v y I = fderiv ℝ u y 1) :
    DifferentiableAt ℂ (fun y => mk (u y) (v y)) x := by
  let ψ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨(1 / (n + 1 : ℝ))/2, 1/(n + 1 : ℝ), by positivity, half_lt_self (by positivity)⟩
  have lim : Tendsto (fun n => (ψ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have l := smooth_lim lim (continuousOn_univ.mp hu.continuous)
    (continuousOn_univ.mp hv.continuous)
  refine (l.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball).differentiableAt
    (ball_mem_nhds x (half_pos hr))
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos hr))] with n hn
  let φ := (ψ n).normed volume
  have c : ContDiff ℝ 1 φ := (ψ n).contDiff_normed (n := 1)
  have k : HasCompactSupport φ := (ψ n).hasCompactSupport_normed
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  refine (cr (smooth_diff hu c k z) (smooth_diff hv c k z)).mpr ?_
  simp only [hu.D_smooth c k, hv.D_smooth c k]
  unfold smooth
  rw [← integral_neg]
  have sub (y) (hy : φ (z - y) ≠ 0) : y ∈ ball x r := by
    have : z - y ∈ Function.support φ := hy
    rw [(ψ n).support_normed_eq, mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at this
    exact (dist_triangle y z x).trans_lt ((add_lt_add (this.trans hn) hz).trans_eq (add_halves r))
  constructor
  · apply integral_congr_ae
    filter_upwards [h] with y hy
    by_cases b : φ (z-y) = 0
    · simp [b]
    · rw [(hy (sub y b)).1, neg_mul]
  · apply integral_congr_ae
    filter_upwards [h] with y hy
    by_cases b : φ (z-y) = 0
    · simp [b]
    · rw [(hy (sub y b)).2]

lemma weyl (hs : IsOpen s) {f : ℂ → ℂ} (hu : Fine (re ∘ f) s) (hv : Fine (im ∘ f) s)
    (h : ∀ᵐ y ∂volume.restrict s, DifferentiableAt ℂ f y) :
    ∀ x ∈ s, DifferentiableAt ℂ f x := by
  intro x hx
  obtain ⟨p, hp, _, _, e⟩ := cutoff hs isCompact_singleton (singleton_subset_iff.mpr hx)
  rw [nhdsSet_singleton] at e
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hs.mem_nhds hx) e)
  have m (w : ℂ → ℝ) {y} (hy : y ∈ ball x r) : w * p =ᶠ[𝓝 y] w := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [Pi.mul_apply, show p z = 1 from (sub hz).2, mul_one]
  refine (weyl_ball (hu.probe hs hp) (hv.probe hs hp) hr ?_).congr_of_eventuallyEq ?_
  · filter_upwards [(ae_restrict_iff' hs.measurableSet).mp
      (h.and (hu.diff.and hv.diff))] with y h'
    intro hy
    rw [(m _ hy).fderiv_eq, (m _ hy).fderiv_eq]
    obtain ⟨d, a, b⟩ := h' (sub hy).1
    exact (cr a b).mp d
  · filter_upwards [e] with y hy
    simp [hy]

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
