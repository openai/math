module

import Mathlib.LinearAlgebra.Dual.Lemmas

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A Sard theorem for analytic maps

For an analytic map between finite-dimensional spaces over ℝ or ℂ,
the critical values form a meagre set.

The proof is by slicing. If a compact set of critical points had image
somewhere dense, we could assume this also in every neighborhood.
Successively: a submersive coordinate of the map is impossible by
induction in its slices; likewise a submersive analytic function constant
on the set is impossible. Thus the first, then higher derivatives vanish.

We also record an analytic submersion chart lemma.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.AnalyticSard

open Filter Set Function Topology Module

variable {𝕜 : Type} [RCLike 𝕜]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

section Split

variable (K : Type) [NormedAddCommGroup K] [NormedSpace 𝕜 K] [FiniteDimensional 𝕜 K]

omit [FiniteDimensional 𝕜 F] in
lemma kernel_rank (L : E →L[𝕜] F) (h : Surjective L) :
    finrank 𝕜 E = finrank 𝕜 F + finrank 𝕜 (LinearMap.ker L.toLinearMap) := by
  have e := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top] at e
  exact e.symm

lemma split_surjective (L : E →L[𝕜] F) (h : Surjective L)
    (d : finrank 𝕜 E = finrank 𝕜 F + finrank 𝕜 K) :
    ∃ P : E →L[𝕜] K, ∃ e : E ≃L[𝕜] F × K, e.toContinuousLinearMap = L.prod P := by
  let U := LinearMap.ker L.toLinearMap
  let a : U ≃ₗ[𝕜] K := LinearEquiv.ofFinrankEq _ _
      (Nat.add_left_cancel ((kernel_rank L h).symm.trans d))
  obtain ⟨p,hp⟩ := LinearMap.exists_extend a.toLinearMap
  let A := L.toLinearMap.prod p
  have hi : Injective A := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y : U := ⟨x, congr_arg Prod.fst hx⟩
    have hz : a y = 0 := (LinearMap.congr_fun hp y).symm.trans (congr_arg Prod.snd hx)
    exact congr_arg Subtype.val ((map_eq_zero_iff a a.injective).mp hz)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_prod,d])).mp hi
  exact ⟨p.toContinuousLinearMap,
    (LinearEquiv.ofBijective A ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

variable [LocallyCompactSpace 𝕜]

/-- Coordinates with the given submersion first, analytic inverses.
Use `AnalyticAt.eventually_analyticAt` to shrink. -/
public lemma chart {f : E → F} {x : E} (hf : AnalyticAt 𝕜 f x)
    (hs : Surjective (fderiv 𝕜 f x))
    (d : finrank 𝕜 E = finrank 𝕜 F + finrank 𝕜 K) :
    ∃ e : OpenPartialHomeomorph E (F × K),
      x ∈ e.source ∧ (∀ y, (e y).1 = f y) ∧
      AnalyticAt 𝕜 e x ∧ AnalyticAt 𝕜 e.symm (e x) := by
  have := FiniteDimensional.proper 𝕜 E
  have := FiniteDimensional.proper 𝕜 (F × K)
  obtain ⟨P,L,hL⟩ := split_surjective K _ hs d
  let g y := (f y, P y)
  have ha : AnalyticAt 𝕜 g x := hf.prod (P.analyticAt _)
  have h : HasFDerivAt g (L : E →L[𝕜] F × K) x := by
    rw [hL]
    exact hf.differentiableAt.hasFDerivAt.prodMk P.hasFDerivAt
  have hc := ha.contDiffAt (n := ⊤)
  exact ⟨hc.toOpenPartialHomeomorph g h (by simp),
    hc.mem_toOpenPartialHomeomorph_source h _, fun _ => rfl,ha,
    (hc.to_localInverse h (by simp)).analyticAt⟩

end Split


open TopologicalSpace

def Rich {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (s : Set X) :=
  ∀ x ∈ s, ∀ U ∈ 𝓝 x, ∃ t ⊆ s, t ⊆ U ∧ IsCompact t ∧ (interior (f '' t)).Nonempty

lemma rich_subset {X Y : Type} [TopologicalSpace X] [RegularSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} (hs : IsCompact s) {f : X → Y} (hf : ContinuousOn f s)
    (h : ¬ IsMeagre (f '' s)) : ∃ r ⊆ s, r.Nonempty ∧ Rich f r := by
  let I := {V : Set X // IsOpen V ∧ IsMeagre (f '' (s ∩ V))}
  let W := ⋃ i : I, i.val
  have hw : IsOpen W := isOpen_iUnion fun i => i.2.1
  have hm : IsMeagre (f '' (s ∩ W)) := by
    obtain ⟨T,hT,hU⟩ := isOpen_iUnion_countable (fun i : I => i.val) (fun i => i.2.1)
    rw [show W = _ from hU.symm]
    simp_rw [inter_iUnion, image_iUnion]
    exact isMeagre_biUnion hT fun i _ => i.2.2
  refine ⟨s \ W, sdiff_subset, ?_, ?_⟩
  · by_contra hn
    have : s ⊆ W := fun x hx => by_contra fun he => hn ⟨x,hx,he⟩
    rw [inter_eq_self_of_subset_left this] at hm
    exact h hm
  intro x hx U hU
  obtain ⟨V,hV,cV,hVU⟩ := exists_mem_nhds_isClosed_subset hU
  have hc := (hs.diff hw).inter_right cV
  refine ⟨_, inter_subset_left, inter_subset_right.trans hVU, hc, ?_⟩
  by_contra hn
  have closed := (hc.image_of_continuousOn (hf.mono (inter_subset_left.trans sdiff_subset))).isClosed
  have m := (closed.isNowhereDense_iff.mpr (not_nonempty_iff_eq_empty.mp hn)).isMeagre
  have mi : IsMeagre (f '' (s ∩ interior V)) := by
    apply (m.union hm).mono
    rw [← image_union]
    apply image_mono
    intro y hy
    by_cases e : y ∈ W
    · exact .inr ⟨hy.1,e⟩
    · exact .inl ⟨⟨hy.1,e⟩,interior_subset hy.2⟩
  exact hx.2 (mem_iUnion.mpr ⟨⟨_,isOpen_interior,mi⟩, mem_interior_iff_mem_nhds.mpr hV⟩)

/-- Induction at source dimension n. -/
def Goal (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F],
    finrank 𝕜 E = n →
    ∀ {s : Set E}, IsCompact s →
      ∀ {f : E → F}, AnalyticOnNhd 𝕜 f s →
        (∀ x ∈ s, ¬Surjective (fderiv 𝕜 f x)) → ¬ (interior (f '' s)).Nonempty

section Product

omit [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] in
lemma compact_slice {s : Set (𝕜 × E)} (hs : IsCompact s) (a : 𝕜) :
    IsCompact {x | (a,x) ∈ s} :=
  (hs.image continuous_snd).of_isClosed_subset
    (hs.isClosed.preimage (continuous_const.prodMk continuous_id))
    (fun x hx => ⟨(a,x),hx,rfl⟩)

variable {s : Set (𝕜 × E)}

lemma const_slice (ih : Goal 𝕜 (finrank 𝕜 E)) (hs : IsCompact s)
    {f : 𝕜 × E → F} (hf : AnalyticOnNhd 𝕜 f s)
    (bad : ∀ x ∈ s, ¬Surjective (fderiv 𝕜 f x))
    (zero : ∀ x ∈ s, x.1 = 0) : ¬ (interior (f '' s)).Nonempty := by
  let z : E → 𝕜 × E := fun x => (0,x)
  have hz (x) : AnalyticAt 𝕜 z x := analyticAt_const.prod analyticAt_id
  intro hint
  refine ih rfl (compact_slice hs 0) (f := f ∘ z)
    (fun x hx => (hf _ hx).comp (hz x)) ?_ (hint.mono (interior_mono ?_))
  · intro x hx
    rw [fderiv_comp x (hf _ hx).differentiableAt (hz x).differentiableAt]
    intro surj
    apply bad _ hx
    intro y
    obtain ⟨u,hu⟩ := surj y
    exact ⟨_,hu⟩
  · rintro _ ⟨⟨a,x⟩,hx,rfl⟩
    have : a = 0 := zero _ hx
    subst a
    exact ⟨x,hx,rfl⟩

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
lemma surj_block (L : 𝕜 × E →L[𝕜] 𝕜 × F)
    (fst : ∀ v, (L v).1 = v.1)
    (surj : Surjective (fun v => (L (0,v)).2)) : Surjective L := by
  rintro ⟨a,y⟩
  obtain ⟨x,hx⟩ := surj (y - (L (a,0)).2)
  refine ⟨(0,x)+(a,0), Prod.ext ((fst _).trans (zero_add _)) ?_⟩
  rw [map_add]
  exact eq_sub_iff_add_eq.mp hx

lemma coord_slice (ih : Goal 𝕜 (finrank 𝕜 E)) (hs : IsCompact s)
    {f : 𝕜 × E → 𝕜 × F} (hf : AnalyticOnNhd 𝕜 f s)
    (bad : ∀ x ∈ s, ¬Surjective (fderiv 𝕜 f x))
    (fst : ∀ x ∈ s, (fun y => (f y).1) =ᶠ[𝓝 x] Prod.fst) :
    ¬ (interior (f '' s)).Nonempty := by
  rintro ⟨⟨a,y⟩,hy⟩
  refine ih rfl (compact_slice hs a) (f := fun x => ((f ∘ Prod.mk a) x).2)
    (fun x hx => ((ContinuousLinearMap.snd 𝕜 𝕜 F).analyticAt _).comp
      ((hf _ hx).comp (analyticAt_const.prod analyticAt_id)))
    ?_ ⟨y, mem_interior_iff_mem_nhds.mpr ?_⟩
  · intro x hx surj
    have d := (hf _ hx).differentiableAt.hasFDerivAt
    rw [(d.comp x ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).snd.fderiv] at surj
    apply bad _ hx
    refine surj_block _ (fun v => ?_) surj
    exact DFunLike.congr_fun (d.fst.unique
      ((ContinuousLinearMap.fst 𝕜 𝕜 E).hasFDerivAt.congr_of_eventuallyEq
        (fst _ hx))) v
  · have h : Tendsto (fun b => (a,b)) (𝓝 y) (𝓝 (a,y)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    refine mem_of_superset (h (mem_interior_iff_mem_nhds.mp hy)) ?_
    rintro b ⟨⟨a',x⟩,hx,e⟩
    have : a' = a := (fst _ hx).self_of_nhds.symm.trans (congr_arg Prod.fst e)
    subst a'
    exact ⟨x,hx,congr_arg Prod.snd e⟩

end Product

variable [LocallyCompactSpace 𝕜]

section Core

variable {f : E → F} {s : Set E}
    (rich : Rich f s) (hf : AnalyticOnNhd 𝕜 f s)
    (bad : ∀ x ∈ s, ¬Surjective (fderiv 𝕜 f x))
    (ih : ∀ m < finrank 𝕜 E, Goal 𝕜 m)

include rich hf bad ih

lemma no_cut {g : E → 𝕜} {x : E} (hx : x ∈ s) (hg : AnalyticAt 𝕜 g x)
    (mode : (∀ y ∈ s, g y = 0) ∨ ∃ L : F →L[𝕜] 𝕜, Surjective L ∧ g = L ∘ f) :
    ¬Surjective (fderiv 𝕜 g x) := by
  intro surj
  have := FiniteDimensional.proper 𝕜 E
  let U := LinearMap.ker (fderiv 𝕜 g x).toLinearMap
  have d : finrank 𝕜 E = finrank 𝕜 𝕜 + finrank 𝕜 U := kernel_rank _ surj
  have ihU : Goal 𝕜 (finrank 𝕜 U) := ih (finrank 𝕜 U) (by rw [d, finrank_self]; omega)
  obtain ⟨e,hx₀,e₁,-,ae⟩ := chart U hg surj d
  have loc : ∀ᶠ y in 𝓝 x, AnalyticAt 𝕜 e.symm (e y) :=
    (e.continuousAt hx₀).eventually ae.eventually_analyticAt
  obtain ⟨t,ht,hloc,hc,hint⟩ := rich x hx _
    (inter_mem (e.open_source.mem_nhds hx₀) (show {y | AnalyticAt 𝕜 e.symm (e y)} ∈ 𝓝 x from loc))
  have cim := hc.image_of_continuousOn (e.continuousOn.mono fun y hy => (hloc hy).1)
  let f' := f ∘ e.symm
  have mem (z) (hz : z ∈ e '' t) :
      z ∈ e.target ∧ e.symm z ∈ s ∧ AnalyticAt 𝕜 e.symm z := by
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨e.map_source (hloc hy).1, by rw [e.left_inv (hloc hy).1]; exact ht hy,
      (hloc hy).2⟩
  have hf' : AnalyticOnNhd 𝕜 f' (e '' t) :=
    fun z hz => (hf _ (mem z hz).2.1).comp (mem z hz).2.2
  have bad' (z) (hz : z ∈ e '' t) : ¬Surjective (fderiv 𝕜 f' z) := by
    obtain ⟨_,hz₁,hz₂⟩ := mem z hz
    rw [fderiv_comp z (hf _ hz₁).differentiableAt hz₂.differentiableAt]
    intro h
    apply bad _ hz₁
    intro y
    obtain ⟨v,hv⟩ := h y
    exact ⟨_,hv⟩
  have hit : (interior (f' '' (e '' t))).Nonempty := by
    refine hint.mono (interior_mono ?_)
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_, mem_image_of_mem e hy, congrArg f (e.left_inv (hloc hy).1)⟩
  rcases mode with h | ⟨L,hL,rfl⟩
  · exact const_slice ihU cim hf' bad'
      (by rintro _ ⟨y,hy,rfl⟩; exact (e₁ y).trans (h y (ht hy))) hit
  obtain ⟨P,W,eW⟩ := split_surjective _ L hL (kernel_rank L hL)
  have Wfst (y) : (W y).1 = L y := congrArg Prod.fst (DFunLike.congr_fun eW y)
  apply coord_slice ihU cim (f := W ∘ f')
    (fun _ hz => (W.toContinuousLinearMap.analyticAt _).comp (hf' _ hz))
  · intro z hz
    rw [(W.hasFDerivAt.comp z (hf' z hz).differentiableAt.hasFDerivAt).fderiv]
    intro h
    apply bad' z hz
    intro y
    obtain ⟨v,hv⟩ := h (W y)
    exact ⟨_, W.injective hv⟩
  · intro z hz
    filter_upwards [e.open_target.mem_nhds (mem z hz).1] with w hw
    exact ((Wfst _).trans (e₁ (e.symm w)).symm).trans (congrArg Prod.fst (e.right_inv hw))
  · rw [image_comp]
    exact (hit.image W).mono
      (interior_maximal (image_mono interior_subset) (W.isOpenMap _ isOpen_interior))

lemma flat (n : ℕ)
    {G : Type} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    (g : E → G) (hg : AnalyticOnNhd 𝕜 g s)
    (mode : ∀ L : G →L[𝕜] 𝕜, Surjective L →
      (∀ y ∈ s, (L ∘ g) y = 0) ∨ ∃ M : F →L[𝕜] 𝕜, Surjective M ∧ L ∘ g = M ∘ f)
    (x : E) (hx : x ∈ s) : iteratedFDeriv 𝕜 (n+1) g x = 0 := by
  have van (y) (hy : y ∈ s) : fderiv 𝕜 g y = 0 := by
    ext v
    rw [zero_apply, ← Module.forall_dual_apply_eq_zero_iff 𝕜]
    intro l
    let L := LinearMap.toContinuousLinearMap l
    by_contra h
    change L ((fderiv 𝕜 g y) v) ≠ 0 at h
    have onto : Surjective (L.comp (fderiv 𝕜 g y)) := by
      intro c
      refine ⟨(c / L (fderiv 𝕜 g y v)) • v, ?_⟩
      rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ _ h
    have hL : Surjective L :=
      fun c => (onto c).imp' (fderiv 𝕜 g y) (fun _ h => h)
    apply no_cut rich hf bad ih hy ((L.analyticAt _).comp (hg _ hy)) (mode L hL)
    rwa [(L.hasFDerivAt.comp y (hg _ hy).differentiableAt.hasFDerivAt).fderiv]
  ext m
  rw [iteratedFDeriv_succ_apply_right]
  cases n with
  | zero => simp [iteratedFDeriv_zero_apply, van x hx]
  | succ n =>
    have := FiniteDimensional.proper 𝕜 G
    have hi := flat n (fderiv 𝕜 g) (fun y hy => (hg y hy).fderiv)
      (fun L _ => .inl (fun y hy => by simp [van y hy])) x hx
    simp [hi]

lemma absurd_rich (ne : s.Nonempty) : False := by
  obtain ⟨x,hx⟩ := ne
  have h (n : ℕ) := flat rich hf bad ih n f hf (fun L hL => .inr ⟨L,hL,rfl⟩) x hx
  have := FiniteDimensional.proper 𝕜 F
  obtain ⟨p,r,hp⟩ := hf x hx
  have loc : ∀ᶠ y in 𝓝 x, f y = f x := by
    have sub : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
      simpa using (show Continuous (fun y => y - x) from by fun_prop).tendsto x
    filter_upwards [sub (Metric.eball_mem_nhds _ hp.r_pos)] with y hy
    have hs := hp.hasSum_iteratedFDeriv hy
    rw [add_sub_cancel] at hs
    refine hs.unique ?_
    convert (hasSum_single (0:ℕ) ?_) using 1
    · simp [iteratedFDeriv_zero_apply]
    · rintro (_|n) hn
      · exact (hn rfl).elim
      · simp [h]
  obtain ⟨t,_,ht,_,hint⟩ := rich x hx _ loc
  rcases subsingleton_or_nontrivial F with hF|hF
  · exact bad x hx (fun _ => ⟨0,Subsingleton.elim ..⟩)
  have : (interior ({f x} : Set F)).Nonempty :=
    hint.mono (interior_mono (image_subset_iff.mpr ht))
  have nb := Module.punctured_nhds_neBot 𝕜 F (f x)
  rw [interior_singleton] at this
  exact this.ne_empty rfl

end Core

lemma proved (n : ℕ) : Goal 𝕜 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E F _ _ _ _ _ _ d s hs f hf bad hi
    subst n
    have := FiniteDimensional.proper 𝕜 E
    have := FiniteDimensional.proper 𝕜 F
    have h : ¬ IsMeagre (f '' s) := fun hm =>
      not_isMeagre_of_isOpen isOpen_interior hi (hm.mono interior_subset)
    obtain ⟨r,hr,ne,rich⟩ := rich_subset hs hf.continuousOn h
    exact absurd_rich rich (hf.mono hr) (fun x hx => bad x (hr hx)) ih ne

public lemma regular_open {f : E → F} :
    IsOpen {x | AnalyticAt 𝕜 f x ∧ Surjective (fderiv 𝕜 f x)} := by
  have := FiniteDimensional.proper 𝕜 E
  have := FiniteDimensional.proper 𝕜 F
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx,hs⟩
  obtain ⟨e,hxe,hf,-,hi⟩ := chart _ hx hs (kernel_rank _ hs)
  filter_upwards [hx.eventually_analyticAt,e.open_source.mem_nhds hxe,
      (e.continuousAt hxe).eventually hi.eventually_analyticAt] with y hy hye hi
  refine ⟨hy, fun v => ⟨fderiv 𝕜 e.symm (e y) (v,0), ?_⟩⟩
  have d : HasFDerivAt f (fderiv 𝕜 f y) (e.symm (e y)) := by
    rw [e.left_inv hye]
    exact hy.differentiableAt.hasFDerivAt
  have de := d.comp (e y) hi.differentiableAt.hasFDerivAt
  have he : (f ∘ e.symm) =ᶠ[𝓝 (e y)] Prod.fst := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hye)] with z hz
    rw [Function.comp_apply, ← hf, e.right_inv hz]
  exact DFunLike.congr_fun (de.unique
    ((ContinuousLinearMap.fst 𝕜 _ _).hasFDerivAt.congr_of_eventuallyEq he)) (v,0)

/-- Critical values (on the analytic locus) are meagre. -/
public theorem meagre (f : E → F) :
    IsMeagre (f '' {x | AnalyticAt 𝕜 f x ∧ ¬Surjective (fderiv 𝕜 f x)}) := by
  have := FiniteDimensional.proper 𝕜 E
  have := FiniteDimensional.proper 𝕜 F
  have hc : IsSigmaCompact {x | AnalyticAt 𝕜 f x ∧ ¬Surjective (fderiv 𝕜 f x)} := by
    have ho : IsOpen {x | AnalyticAt 𝕜 f x} :=
      isOpen_iff_mem_nhds.mpr fun _ hx => AnalyticAt.eventually_analyticAt hx
    have lc : IsLocallyClosed {x | AnalyticAt 𝕜 f x ∧ ¬Surjective (fderiv 𝕜 f x)} := by
      refine ⟨_, _, ho, (regular_open (𝕜 := 𝕜) (f := f)).isClosed_compl, ?_⟩
      ext; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_compl_iff]; tauto
    have := lc.locallyCompactSpace
    rw [isSigmaCompact_iff_sigmaCompactSpace]
    infer_instance
  obtain ⟨s,hs,he⟩ := hc
  rw [← he,image_iUnion]
  apply isMeagre_iUnion
  intro i
  have sub := (iUnion_subset_iff.mp he.subset) i
  have hf : AnalyticOnNhd 𝕜 f (s i) := fun _ hx => (sub hx).1
  exact (((hs i).image_of_continuousOn hf.continuousOn).isClosed.isNowhereDense_iff.mpr
    (not_nonempty_iff_eq_empty.mp (proved _ rfl (hs i) hf
      (fun _ hx => (sub hx).2)))).isMeagre

end OAI.NumberTheory.Transcendence.AnalyticSard
