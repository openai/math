module
public import OAI.Yamabe.Boundary.JetComposition
public import OAI.Yamabe.Manifolds.FramedBundle.NormalJets
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Sobolev.SobolevEmbedding
import OAI.Yamabe.Boundary.TorusJetTrace
import OAI.Yamabe.Boundary.JointJetExtension
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Boundary.JetLemmas
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Sobolev.LocalModes
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace OAI

/-!
# Traces of Sobolev sections along a framed tube

Representing a section in the tube frame and extending it periodically gives
bounded linear normal trace operators. Conversely, inserting periodic fields
with a smooth cutoff realizes arbitrary normal jets in the trace spaces. In particular
the normal jets of orders below the Sobolev order are jointly surjective.
-/

namespace Yamabe.Manifolds.FramedBundle

noncomputable section
open Boundary Boundary.Jet Sobolev Set Filter Topology

local notation "T" => UnitAddTorus (Fin 3)
variable {X E : Type}
  [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m i : ℕ} [HighOrder m]
  {t : Tube X T} {P : FramedVectorBundle X T E} (ht : t.Regular) (hP : P.Compatible t)

/-! ## Periodic coordinate and tube frame -/

include ht in
omit [Domain X] [CompactSpace X] in
private lemma usable_coord {D : Type} [Model X D]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [Unparameterized X] [RegularModel X ⊤] {x : X} (hx : x ∈ t.range) :
    SmoothAt ⊤ (periodize ∘ t.inv) x ∧ Function.Bijective (diff (periodize ∘ t.inv) x) := by
  have hi : Function.Bijective (diff t.inv x) := (ht.invertible_inv hx).bijective
  have hs := ht.smoothAt_inv hx
  have hc := smooth_periodize (t.inv x)
  refine ⟨hc.comp hs, ?_⟩
  rw [diff_comp (hc.of_le le_top) (hs.of_le le_top)]
  exact (isInvertible_diff_periodize _).bijective.comp hi

include ht hP in
omit [CompactSpace X] [FiniteDimensional ℝ E] in
private lemma in_frame {R : Type} [TopologicalSpace R] [Space R]
    {n : ℕ∞} {f : R → X → E} {r : R} {x : X} (hx : x ∈ t.range) :
    P.bundle.MixedSection n m f r x ↔
      MixedRegularity n m (fun q y => (P.frame (t.inv y)).symm (f q y)) r x :=
  Bundle.MixedSectionWithin.frame (((hP.frame_range ht).smoothFrameAt (ht.mem_nhds hx)).of_le le_top)

private lemma compact_times (s : Side) {C : Set ℝ} (hc : IsCompact C) :
    IsCompact ((C ∩ times s) ×ˢ (univ : Set T)) := by
  have hs : IsClosed (times s) := by
    cases s
    · exact isClosed_Iic
    · exact isClosed_Ici
    · exact isClosed_univ
  exact (hc.inter_right hs).prod isCompact_univ

omit [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X] in
private lemma times_subset_domain {C : Set ℝ} (hc : C ⊆ Ioo (-t.width) t.width) :
    (C ∩ times t.side) ×ˢ univ ⊆ t.domain := by
  rw [Tube.domain, Tube.span, span_side _ t.width_pos]
  exact prod_mono (inter_subset_inter hc Subset.rfl) Subset.rfl

/-! ## Lift and trace -/

section Trace

include ht hP

private lemma exists_lift_compact {K : Set TorusCylinder} (hc : IsCompact K)
    (hk : K ⊆ t.domain) (hi : InjOn periodize K) :
    ∃ L : P.bundle.SobolevSections m →L[ℝ] Modes (Fin 4) E m,
      ∀ u : P.bundle.SobolevSections m, ∀ z ∈ K, P.inTubeFrame t u z = (L u).eval (periodize z) := by
  cases domain X
  have hr : t.embedding '' K ⊆ t.range := image_mono hk
  have hc' := hc.image_of_continuousOn (ht.continuousOn.mono hk)
  have hi' : InjOn (periodize ∘ t.inv) (t.embedding '' K) := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    rw [Function.comp_apply, Function.comp_apply, t.inv_embedding (hk hz), t.inv_embedding (hk hw)] at he
    exact congrArg t.embedding (hi hz hw he)
  let f (u : P.bundle.SobolevSections m) (x : X) := (P.frame (t.inv x)).symm (u x)
  have hm (x) (hx : x ∈ t.embedding '' K) : MixedRegularity 1 m f 0 x :=
    (in_frame ht hP (hr hx)).mp ((Bundle.smoothAt_iff_mixedSection hP.regular_bundle).mp smoothAt_id x)
  have hs (c : ℝ) (u : P.bundle.SobolevSections m) (x : X) : f (c • u) x = c • f u x :=
    map_smul (P.frame (t.inv x)).symm c (u x)
  obtain ⟨L, hL⟩ := exists_modes_clm_of_mixedRegularity (by simp) hc'
    (fun _ hx => usable_coord ht (hr hx)) hi' hm hs
  refine ⟨L, fun u z hz => ?_⟩
  have he := (hL _ (mem_image_of_mem _ hz)).self_of_nhds u
  unfold f at he
  rw [Function.comp_apply, t.inv_embedding (hk hz)] at he
  exact he.symm

private lemma exists_lift_strip {r : ℝ} (hr : r < t.width) (hr' : r < 1/2) :
    ∃ L : P.bundle.SobolevSections m →L[ℝ] Modes (Fin 4) E m,
      ∀ u : P.bundle.SobolevSections m, ∀ z ∈ slab t.side, |z.1| ≤ r → P.inTubeFrame t u z = (L u).eval (periodize z) := by
  have h (b) (hb : r < b) : Icc (-r) r ⊆ Ioo (-b) b :=
    Icc_subset_Ioo (neg_lt_neg hb) hb
  obtain ⟨L, hL⟩ := exists_lift_compact (m := m) ht hP (compact_times _ isCompact_Icc)
    (times_subset_domain (h _ hr))
    (injOn_periodize.mono (prod_mono (inter_subset_left.trans (h _ hr')) Subset.rfl))
  exact ⟨L, fun u z hz hzr => hL u z ⟨⟨abs_le.mp hzr, hz.1⟩, trivial⟩⟩

public theorem exists_modes (u : P.bundle.SobolevSections m) {r : ℝ} (hr : r < t.width)
    (hr' : r < 1/2) :
    ∃ a : Modes (Fin 4) E m,
      ∀ z ∈ slab t.side, |z.1| ≤ r → P.inTubeFrame t u z = a.eval (periodize z) := by
  obtain ⟨L, hL⟩ := exists_lift_strip (m := m) ht hP hr hr'
  exact ⟨L u, hL u⟩

private lemma exists_lift_germ :
    ∃ L : P.bundle.SobolevSections m →L[ℝ] Modes (Fin 4) E m,
      ∀ u : P.bundle.SobolevSections m, P.inTubeFrame t u =ᶠ[nb t.side] (L u).eval ∘ periodize := by
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min t.width_pos (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨L, hL⟩ := exists_lift_strip (m := m) ht hP
    (lt_of_lt_of_le hr' (min_le_left _ _)) (lt_of_lt_of_le hr' (min_le_right _ _))
  refine ⟨L, fun u => (nb_basis _).eventually_iff.mpr ⟨r,hr,?_⟩⟩
  rw [span_side _ hr]
  intro z hz
  exact hL u z ⟨hz.1.2,trivial⟩ (abs_lt.mpr hz.1.1).le

public theorem regGerm (u : P.bundle.SobolevSections m) :
    SobolevGerm m t.side (P.inTubeFrame t u) := by
  obtain ⟨L, hL⟩ := exists_lift_germ (m := m) ht hP
  exact ⟨L u, hL u⟩

public theorem coef_normalJet (hi : i < m) (u : P.bundle.SobolevSections m) :
    (P.normalJet t m i u).coef = coeff t.side (P.inTubeFrame t u) i := by
  obtain ⟨L, hL⟩ := exists_lift_germ (m := m) ht hP
  exact P.normalJet_spec_of t m i
    ⟨(TorusJet.traceL m i).comp L, fun v => (coeff_eq_trace (hL v) hi).symm⟩ u

public theorem coef_boundaryTrace (u : P.bundle.SobolevSections m) :
    (P.boundaryTrace t m u).coef = coeff t.side (P.inTubeFrame t u) 0 :=
  coef_normalJet ht hP (lt_of_lt_of_le (by decide) (high_order m)) u

public theorem eval_boundaryTrace (u : P.bundle.SobolevSections m) (y : T) :
    (P.boundaryTrace t m u).eval y = P.inTubeFrame t u (0,y) := by
  rw [Modes.eval, coef_boundaryTrace ht hP]
  exact (regGerm ht hP u).synthesize_coeff_zero y

end Trace

/-! ## Insertion -/

section Insert

variable {κ : ℝ → ℝ} (hκ : Smooth ⊤ κ)
  (hs : tsupport κ ⊆ Ioo (-t.width) t.width)

private def IsTubeInsertion (P : FramedVectorBundle X T E) (t : Tube X T) (κ : ℝ → ℝ)
    (f : Modes (Fin 4) E m → X → E) : Prop :=
  ∀ a, (∀ z ∈ t.domain, P.inTubeFrame t (f a) z = κ z.1 • a.eval (periodize z)) ∧
    ∀ x ∉ t.range, f a x = 0

variable {f : Modes (Fin 4) E m → X → E}

omit [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X] [FiniteDimensional ℝ E] [HighOrder m]
    in
private lemma IsTubeInsertion.in_range (hf : IsTubeInsertion P t κ f) (a : Modes (Fin 4) E m)
    {x : X} (hx : x ∈ t.range) :
    (P.frame (t.inv x)).symm (f a x) = κ (t.inv x).1 • a.eval (periodize (t.inv x)) := by
  have he := (hf a).1 _ (t.mapsTo_inv hx)
  rw [inTubeFrame, t.embedding_inv hx] at he
  exact he

include ht hs in
omit [CompactSpace X] [FiniteDimensional ℝ E] [HighOrder m] in
private lemma IsTubeInsertion.outside (hf : IsTubeInsertion P t κ f) {x : X} (hx : x ∉ t.range) :
    ∀ᶠ y in 𝓝 x, ∀ a, f a y = 0 := by
  cases domain X
  let K := (tsupport κ ∩ times t.side) ×ˢ (univ : Set T)
  have hk : K ⊆ t.domain := times_subset_domain hs
  have hc : IsCompact K :=
    compact_times _ (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (hs.trans Ioo_subset_Icc_self))
  have hc' := (hc.image_of_continuousOn (ht.continuousOn.mono hk)).isClosed
  filter_upwards [hc'.isOpen_compl.mem_nhds (show x ∉ t.embedding '' K from
    fun hx' => hx (image_mono hk hx'))] with y hy a
  by_cases hyr : y ∈ t.range
  · have hout : (t.inv y).1 ∉ tsupport κ := by
      intro h
      have hz := dom_subset_slab t (t.mapsTo_inv hyr)
      exact hy ⟨_, ⟨⟨h,hz.1⟩,trivial⟩, t.embedding_inv hyr⟩
    apply (P.frame (t.inv y)).symm.injective
    rw [hf.in_range a hyr, image_eq_zero_of_notMem_tsupport hout, zero_smul, map_zero]
  · exact (hf a).2 y hyr

include ht hP hκ hs in
private lemma IsTubeInsertion.hasSobolevRegularity (hf : IsTubeInsertion P t κ f)
    (a : Modes (Fin 4) E m) :
    P.bundle.SobolevSection m (f a) := by
  rw [Bundle.sob_iff hP.regular_bundle]
  intro x
  by_cases hx : x ∈ t.range
  · rw [in_frame ht hP hx]
    cases domain X
    obtain ⟨hc,hd⟩ := usable_coord ht hx
    have hm₁ : MixedRegularity ⊤ m (fun _ y => a.eval (periodize (t.inv y))) (0:ℝ) x :=
      MixedRegularityWithin.of_eval (g := fun _ => a) hc hd.2 smoothWithin_const
    have hm₂ : MixedRegularity ⊤ m (fun _ y => κ (t.inv y).1) (0:ℝ) x :=
      MixedRegularityWithin.space ((hκ.comp_smoothAt (ht.smoothAt_inv hx).fst).of_le le_top)
    have hm : MixedRegularity ⊤ m (fun _ y => κ (t.inv y).1 • a.eval (periodize (t.inv y))) (0:ℝ) x :=
      (MixedRegularityWithin.prodMk hm₂ hm₁).post (g := fun z => z.1 • z.2)
        (SmoothAt.of_contDiff (contDiff_fst.smul contDiff_snd))
    refine MixedRegularity.congr hm ?_
    filter_upwards [continuousAt_snd (ht.mem_nhds hx)] with z hz
    exact hf.in_range a hz
  · refine Bundle.MixedSection.congr Bundle.MixedSectionWithin.zero ?_
    exact ((continuousAt_snd (p := ((0:ℝ),x))).eventually (hf.outside ht hs hx)).mono
      fun _ hy => hy a

include ht hP hκ hs

private lemma insertModes_ok : IsTubeInsertion P t κ (fun a => (P.insertModes t m κ a).val) := by
  classical
  let ev (x : X) : Modes (Fin 4) E m →L[ℝ] E :=
    if x ∈ t.range then
      (P.frame (t.inv x)).toContinuousLinearMap.comp
        (κ (t.inv x).1 • Modes.evalAt (NormalDerivatives.half_lt m) (periodize (t.inv x)))
    else 0
  have he : IsTubeInsertion P t κ (fun a x => ev x a) := by
    refine fun a => ⟨fun z hz => ?_, fun x hx => ?_⟩
    · rw [inTubeFrame]
      simp [ev, t.mapsTo hz, t.inv_embedding hz]
    · simp [ev, hx]
  exact P.insertModes_spec_of t m κ
    ⟨HilbertSections.lift ev (he.hasSobolevRegularity ht hP hκ hs), he⟩

public theorem inTubeFrame_insertModes (a : Modes (Fin 4) E m) {z : TorusCylinder}
    (hz : z ∈ t.domain) :
    P.inTubeFrame t (P.insertModes t m κ a) z = κ z.1 • a.eval (periodize z) :=
  (insertModes_ok ht hP hκ hs a).1 z hz

public theorem insertModes_eq_zero (a : Modes (Fin 4) E m) {x : X} (hx : x ∉ t.range) :
    P.insertModes t m κ a x = 0 :=
  (insertModes_ok ht hP hκ hs a).2 x hx

public theorem insertModes_eventually_eq_zero {x : X} (hx : x ∉ t.range) :
    ∀ᶠ x' in 𝓝 x, ∀ a, P.insertModes t m κ a x' = 0 :=
  (insertModes_ok ht hP hκ hs).outside ht hs hx

end Insert

/-! ## Sections -/

include ht hP

/-- Realize periodic germs by one bounded linear operator. -/
public lemma exists_periodic_germ_extension :
    ∃ L : Modes (Fin 4) E m →L[ℝ] P.bundle.SobolevSections m,
      ∀ a, P.inTubeFrame t (L a) =ᶠ[nb t.side] a.eval ∘ periodize := by
  obtain ⟨R, hR, hR'⟩ := exists_between t.width_pos
  obtain ⟨r, hr, hr'⟩ := exists_between hR
  let κ : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hr'⟩
  have hκ : Smooth ⊤ κ := Smooth.of_contDiff κ.contDiff
  have hs : tsupport κ ⊆ Ioo (-t.width) t.width := by
    rw [κ.tsupport_eq, Real.closedBall_eq_Icc, zero_sub, zero_add]
    exact Icc_subset_Ioo (neg_lt_neg hR') hR'
  have he : ∀ᶠ z in nb t.side, κ z.1 = 1 := by
    rw [eventually_nb]
    filter_upwards [κ.eventuallyEq_one.filter_mono nhdsWithin_le_nhds] with x hx
    exact fun _ => hx
  refine ⟨P.insertModes t m κ, fun a => ?_⟩
  filter_upwards [dom_mem_nb t, he] with z hz hz'
  rw [inTubeFrame_insertModes ht hP hκ hs a hz, hz', one_smul, Function.comp_apply]

public theorem exists_normalJet_section (hi : i < m) :
    ∃ L : Trace (m-i) E →L[ℝ] P.bundle.SobolevSections m,
      (∀ a, P.normalJet t m i (L a) = a) ∧
      (∀ j < m, j ≠ i → ∀ a, P.normalJet t m j (L a) = 0) := by
  obtain ⟨R, hR⟩ := exists_periodic_germ_extension (m := m) ht hP
  obtain ⟨S, hS, -⟩ := TorusJet.hasJointExtension E m i hi
  have he (a) (j) (hj : j < m) :
      (P.normalJet t m j (R (S a))).coef = if j = i then a.coef else 0 := by
    rw [coef_normalJet ht hP hj, coeff_eq_trace (hR _) hj, TorusJet.coef_traceL hj]
    exact hS a j hj
  refine ⟨R.comp S, fun a => Modes.coef_injective ?_, fun j hj hji a => Modes.coef_injective ?_⟩
  · rw [ContinuousLinearMap.comp_apply, he a i hi, ite_eq_left rfl]
  · rw [ContinuousLinearMap.comp_apply, he a j hj, ite_eq_right hji, Modes.coef_zero]

public theorem surjective_normalJet (hi : i < m) :
    Function.Surjective (P.normalJet t m i) := by
  obtain ⟨L, hL, -⟩ := exists_normalJet_section ht hP hi
  exact fun a => ⟨L a,hL a⟩

public theorem surjective_boundaryTrace :
    Function.Surjective (P.boundaryTrace t m) :=
  surjective_normalJet ht hP (lt_of_lt_of_le (by decide) (high_order m))

public theorem exists_jets (a : (i : ℕ) → Trace (m-i) E) :
    ∃ u : P.bundle.SobolevSections m, ∀ i < m, P.normalJet t m i u = a i := by
  choose L hL hL' using fun i : Fin m => exists_normalJet_section ht hP i.isLt
  refine ⟨∑ i : Fin m, L i (a i), fun j hj => ?_⟩
  rw [map_sum, Finset.sum_eq_single (⟨j,hj⟩ : Fin m)]
  · exact hL ⟨j,hj⟩ _
  · intro i _ hij
    exact hL' i j hj (fun he => hij (Fin.ext he.symm)) _
  · exact fun h => (h (Finset.mem_univ _)).elim

end

end Yamabe.Manifolds.FramedBundle

end OAI
