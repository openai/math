module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.ScalarEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Cutoffs

/-!
# Scalar Dirichlet principle

For the hole problem. Any Light variation zero on the holes is
orthogonal (Dirichlet inner product) to a Solution. Local proof:
to integrate by parts near a rim, replace the Solution gradient by
the gradient read a factor t (near one) farther from the centre.
Then divergence still vanishes (on a neighborhood of where it is
needed) and dominated convergence applies.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology
open SurfaceMetric InnerProductSpace
open scoped ContDiff

@[expose] def stitch (A B : ℂ →L[ℝ] ℝ) := A 1 * B 1 + A Complex.I * B Complex.I

@[expose] def woven (f g : ℂ → ℝ) (z : ℂ) := stitch (fderiv ℝ f z) (fderiv ℝ g z)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {u v w : S → ℝ}

/-- Unnormalized gradient pairing. -/
@[expose] def paired (u v : S → ℝ) := total (u + v) - total u - total v

lemma paired_comm : paired u v = paired v u := by
  rw [paired, add_comm, paired]
  ring

lemma Light.const (a : ℝ) : Light (fun _ : S => a) :=
  .lip (fun _ _ _ => ⟨0, univ, univ_mem, LipschitzOnWith.of_dist_le_mul
    (fun _ _ _ _ => by simp)⟩)

lemma Light.zero : Light (0 : S → ℝ) := .const 0

section
variable [IsSurface S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]

@[expose] def twist (u v : S → ℝ) (s : Set S) :=
  (load (u+v)).real s - (load u).real s - (load v).real s

omit [IsSurface S] [CompactSpace S] in
lemma paired_eq : paired u v = twist u v univ := by
  rw [paired, twist, total_eq, total_eq, total_eq]

variable {r s : Set S}

lemma Light.twist_union (hu : Light u) (hv : Light v) (hd : Disjoint r s)
    (m : MeasurableSet s) :
    twist u v (r ∪ s) = twist u v r + twist u v s := by
  have := (hu.add hv).finite
  have := hu.finite
  have := hv.finite
  unfold twist
  rw [measureReal_union hd m, measureReal_union hd m, measureReal_union hd m]
  ring

lemma Light.tile_pair (hu : Light u) (hv : Light v) (c : Tile S) {d : Set ℂ}
    (m : MeasurableSet d) (sub : d ⊆ c.source) :
    twist u v (c '' d) = (∫ z in d, woven (u ∘ c) (v ∘ c) z) ∧
      IntegrableOn (woven (u ∘ c) (v ∘ c)) d := by
  have ae : (fun z => ink ((u+v) ∘ c) z / 2 - ink (u ∘ c) z / 2 - ink (v ∘ c) z / 2)
      =ᵐ[volume.restrict d] woven (u ∘ c) (v ∘ c) := by
    apply ae_restrict_of_ae_restrict_of_subset sub
    filter_upwards [(hu c).diff, (hv c).diff] with z h k
    rw [ink, ink, ink, show (u+v) ∘ c = u ∘ c + v ∘ c from rfl]
    simp only [fderiv_add h k, ← dual_sq, add_apply, woven, stitch]
    ring
  have i := ((hu.int c).mono_set sub).integrable.div_const 2
  have j := ((hv.int c).mono_set sub).integrable.div_const 2
  have k := (((hu.add hv).int c).mono_set sub).integrable.div_const 2
  refine ⟨?_, ((k.sub i).sub j).congr ae⟩
  rw [twist, (hu.add hv).image c m sub, hu.image c m sub, hv.image c m sub,
    ← integral_congr_ae ae, ← integral_sub k i]
  exact (integral_sub (k.sub i) j).symm

end

variable [IsSurface S] [CompactSpace S]

lemma Light.paired_add (hu : Light u) (hv : Light v) (hw : Light w) :
    paired u (v + w) = paired u v + paired u w := by
  borelize S
  rw [paired_eq, paired_eq, paired_eq]
  refine tileInduction (fun s => twist u (v+w) s = twist u v s + twist u w s)
    univ (by simp [twist]) ?_ ?_ MeasurableSet.univ
  · intro s t _ m hd a b
    rw [hu.twist_union (hv.add hw) hd m, a, b, hu.twist_union hv hd m, hu.twist_union hw hd m]
    ring
  intro c d m sub _
  obtain ⟨a,i⟩ := hu.tile_pair hv c m sub
  obtain ⟨b,j⟩ := hu.tile_pair hw c m sub
  rw [(hu.tile_pair (hv.add hw) c m sub).1, a, b, ← integral_add i j]
  apply integral_congr_ae
  apply ae_restrict_of_ae_restrict_of_subset sub
  filter_upwards [(hv c).diff, (hw c).diff] with z h k
  rw [show (v+w) ∘ c = v ∘ c + w ∘ c from rfl]
  simp only [woven, stitch, fderiv_add h k, add_apply]
  ring

lemma Light.paired_self (hu : Light u) : paired u u = 2 * total u := by
  borelize S
  have := hu.finite
  rw [paired_eq, total_eq]
  refine tileInduction (fun s => twist u u s = 2 * (load u).real s) univ
    (by simp [twist]) ?_ ?_ MeasurableSet.univ
  · intro s t _ m hd a b
    rw [hu.twist_union hu hd m, a, b, measureReal_union hd m, mul_add]
  intro c d m sub _
  rw [(hu.tile_pair hu c m sub).1, hu.image c m sub, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [woven, stitch, ink, ← dual_sq]
  ring

lemma Light.twist_nil [MeasurableSpace S] [BorelSpace S] (hu : Light u) (hv : Light v)
    {s : Set S} (m : MeasurableSet s) (h : ∀ x ∈ s, ∃ a, v =ᶠ[𝓝 x] fun _ => a) :
    twist u v s = 0 := by
  refine tileInduction (fun s => twist u v s = 0) s (by simp [twist]) ?_ ?_ m
  · intro _ _ _ n hd a b
    rw [hu.twist_union hv hd n, a,b, add_zero]
  intro c d n sub hs
  rw [(hu.tile_pair hv c n sub).1]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  obtain ⟨a, ha⟩ := h _ (hs (mem_image_of_mem _ hz))
  have e : v ∘ c =ᶠ[𝓝 z] fun _ => a := ha.comp_tendsto (c.continuousAt (sub hz))
  rw [woven, e.fderiv_eq]
  simp [stitch]

lemma Light.paired_const (hu : Light u) (a : ℝ) : paired u (fun _ => a) = 0 := by
  borelize S
  rw [paired_eq]
  exact hu.twist_nil (.const a) .univ fun _ _ => ⟨a, .refl ..⟩

lemma Light.paired_tile (hu : Light u) (hv : Light v) (c : Tile S) {K : Set ℂ}
    (hk : IsCompact K) (sub : K ⊆ c.source)
    (h : ∀ x, x ∉ c '' K → ∃ a, v =ᶠ[𝓝 x] fun _ => a) :
    paired u v = ∫ z in K, woven (u ∘ c) (v ∘ c) z := by
  borelize S
  have m := (hk.image_of_continuousOn (c.continuousOn.mono sub)).measurableSet
  rw [paired_eq, ← union_compl_self (c '' K), hu.twist_union hv disjoint_compl_right m.compl,
    hu.twist_nil hv m.compl h, add_zero, (hu.tile_pair hv c hk.measurableSet sub).1]

/-! ## Flat calculation -/

section
variable {f g : ℂ → ℝ} {s K : Set ℂ}

lemma Fine.ibp_set (hg : Fine g s) (hs : IsOpen s) (hk : IsCompact K)
    (sub : K ⊆ s) (h : EqOn g 0 (s \ K)) {r : Set ℂ}
    (op : IsOpen r) (ks : K ⊆ r) (hf : ContDiffOn ℝ 1 f r) (a : ℂ) :
    IntegrableOn (fun z => f z * fderiv ℝ g z a) K ∧
    IntegrableOn (fun z => fderiv ℝ f z a * g z) K ∧
    (∫ z in K, f z * fderiv ℝ g z a) = -(∫ z in K, fderiv ℝ f z a * g z) := by
  obtain ⟨φ, hp, _, _, he⟩ := cutoff (hs.inter op) hk (subset_inter sub ks)
  let v := φ * f
  have pv : Probe v s :=
    (hp.mul (hs.inter op) (hf.mono inter_subset_right)).mono inter_subset_left
  have e (z : ℂ) (hz : z ∈ K) : v =ᶠ[𝓝 z] f := by
    simpa using (he.filter_mono (nhds_le_nhdsSet hz)).mul (EventuallyEq.refl _ f)
  have L : K.indicator (fun z => f z * fderiv ℝ g z a)
      = (fun z => fderiv ℝ g z a * v z) := by
    ext z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, (e z hz).self_of_nhds, mul_comm]
    rw [indicator_of_notMem hz]
    by_cases m : z ∈ s
    · have gg : g =ᶠ[𝓝 z] 0 :=
        h.eventuallyEq_of_mem ((hs.sdiff hk.isClosed).mem_nhds ⟨m,hz⟩)
      simp [gg.fderiv_eq]
    · simp [(pv.out m).self_of_nhds]
  have R : K.indicator (fun z => fderiv ℝ f z a * g z)
      = (fun z => g z * fderiv ℝ v z a) := by
    ext z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, (e z hz).fderiv_eq, mul_comm]
    rw [indicator_of_notMem hz]
    by_cases m : z ∈ s
    · simp [h (show z ∈ s \ K from ⟨m,hz⟩)]
    · simp [(pv.out m).fderiv_eq]
  simp only [← integrable_indicator_iff hk.measurableSet, ← integral_indicator hk.measurableSet,
    L, R]
  have i := hg.rough.pair hs pv a
  exact ⟨i.1, i.2, hg.ibp a v pv.c pv.k pv.sub⟩

lemma Fine.ibp_stitch (hg : Fine g s) (hs : IsOpen s) (hk : IsCompact K)
    (sub : K ⊆ s) (h : EqOn g 0 (s \ K)) {t : ℝ}
    (hf : ∀ z ∈ K, HarmonicAt f (t • z)) :
    IntegrableOn (fun z => stitch (fderiv ℝ f (t • z)) (fderiv ℝ g z)) K ∧
    (∫ z in K, stitch (fderiv ℝ f (t • z)) (fderiv ℝ g z)) = 0 := by
  let v (a z : ℂ) := fderiv ℝ f (t • z) a
  let r := {z | HarmonicAt f (t • z)}
  have op : IsOpen r := (isOpen_setOfPred_harmonicAt f).preimage ((continuous_const (y := t)).smul continuous_id)
  have sm z (hz : z ∈ r) : ContDiffAt ℝ 1 (fderiv ℝ f) (t • z) := hz.1.fderiv_right le_rfl
  have cv (a : ℂ) : ContDiffOn ℝ 1 (v a) r :=
    fun z hz => ((sm z hz).comp (f := fun y => t • y) z (by fun_prop) |>.clm_apply
      contDiffAt_const).contDiffWithinAt
  have ibp a := hg.ibp_set hs hk sub h op (fun _ hx => hf _ hx) (cv a) a
  obtain ⟨l,m,e⟩ := ibp 1
  obtain ⟨l',m',e'⟩ := ibp Complex.I
  refine ⟨l.integrable.add l', ?_⟩
  refine (integral_add l.integrable l'.integrable).trans ?_
  rw [e, e', ← neg_add, ← integral_add m.integrable m'.integrable, neg_eq_zero]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  have d := (sm z (hf z hz)).differentiableAt one_ne_zero
  have p (a) : fderiv ℝ (v a) z a = t * fderiv ℝ (fderiv ℝ f) (t • z) a a := by
    let c : ℂ → ℂ := fun y => t • y
    have k := (d.hasFDerivAt.comp (f := c) z ((hasFDerivAt_id z).const_smul t)).clm_apply
      (hasFDerivAt_const (c := a) ..)
    refine (DFunLike.congr_fun k.fderiv a).trans ?_
    simp [-Complex.real_smul]
  -- Laplacian expansion: cf. Mathlib Mathlib.Analysis.Complex.Harmonic.Analytic
  have lap := (hf z hz).2.self_of_nhds
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, -Complex.real_smul] at lap
  rw [p, p, ← add_mul, ← mul_add, lap, mul_zero, zero_mul]

lemma stitch_bound (A B : ℂ →L[ℝ] ℝ) : ‖stitch A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  have h (x : ℂ) (hx : ‖x‖ = 1) : ‖A x * B x‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (by simpa [hx] using A.le_opNorm x)
      (by simpa [hx] using B.le_opNorm x) (norm_nonneg _) (norm_nonneg _)
  rw [two_mul, add_mul]
  exact (norm_add_le ..).trans (add_le_add (h 1 (by simp)) (h Complex.I (by simp)))

lemma Fine.radial (hg : Fine g s) (hs : IsOpen s) (hk : IsCompact K)
    (sub : K ⊆ s) (h : EqOn g 0 (s \ K))
    (hf : LocallyLipschitzOn s f)
    (ae : ∀ᵐ z ∂volume.restrict K, HarmonicAt f z)
    (push : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ z ∈ K, HarmonicAt f (t • z)) :
    (∫ z in K, woven f g z) = 0 := by
  obtain ⟨D,k,inc,ds⟩ := exists_compact_between hk hs sub
  obtain ⟨L,lip⟩ := (hf.mono ds).exists_lipschitzOnWith_of_compact k
  obtain ⟨u,v,ou,_,un,vk,img⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : ℝ))) hk
    (isOpen_interior (s := D) |>.preimage (continuous_fst.smul continuous_snd))
    (by rintro ⟨_,z⟩ ⟨rfl,hz⟩; simpa using inc hz)
  let p (t : ℝ) z := stitch (fderiv ℝ f (t • z)) (fderiv ℝ g z)
  have eq := push.mono fun _ => hg.ibp_stitch hs hk sub h
  suffices Tendsto (fun t => ∫ z in K, p t z) (𝓝[>] 1) (𝓝 (∫ z in K, woven f g z)) from
    tendsto_nhds_unique this (tendsto_const_nhds.congr' (eq.mono fun _ hh => hh.2.symm))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => 2 * L * ‖fderiv ℝ g z‖) (eq.mono fun _ hh => hh.1.integrable.1) ?_
    (((hg.rough.loc hs).integrableOn_compact_subset sub hk).integrable.norm.const_mul _) ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ou.mem_nhds (un rfl))] with t ht
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    refine (stitch_bound ..).trans ?_
    have dz : t • z ∈ interior D := @img (t,z) ⟨ht, vk hz⟩
    gcongr
    exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp dz) lip
  · filter_upwards [ae] with z hz
    have c : Continuous fun A => stitch A (fderiv ℝ g z) := by unfold stitch; fun_prop
    refine (c.tendsto _).comp ((hz.1.continuousAt_fderiv (by decide)).tendsto.comp ?_)
    simpa only [one_smul] using
      ((show Continuous (fun t : ℝ => t • z) by fun_prop).tendsto (1:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 1))
end

/-! ## Localization -/

variable {ι : Type} {P : ι → SurfaceEnergy.Port S} {a : ι → ℝ}

open scoped Manifold

@[expose] def Vanish (P : ι → SurfaceEnergy.Port S) (v : S → ℝ) : Prop :=
  Light v ∧ ∀ i, EqOn v 0 (P i).disk

omit [IsSurface S] [CompactSpace S] in
lemma Vanish.cut (hv : Vanish P v) {b : S → ℝ}
    (hb : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ b) :
    Vanish P (v * b) :=
  ⟨fun c => (hv.1 c).mul c.open_source fun z hz =>
    ((contMDiffAt_iff_contDiffAt.mp ((hb _).comp z (MeromorphicJets.soft (c.hol hz)))).of_le
      (by simp)).contDiffWithinAt,
    fun i x hx => by simp [hv.2 i hx]⟩

-- Localize supported in one tile; choose K compact representing
-- a neighborhood. For the rim case, finish by restricting K to the
-- closed annulus.
lemma Light.localize (hu : Light u) (hv : Vanish P v)
    (loc : ∀ x, ∃ t ∈ 𝓝 x, ∀ w, Vanish P w → EqOn w 0 tᶜ → paired u w = 0) :
    paired u v = 0 := by
  refine patches (Vanish P) (fun w => paired u w = 0) hv
    (isClosed_tsupport v).isCompact (fun _ => hu.paired_const 0) ?_ ?_
  · intro w w' h h' p p'
    rw [hu.paired_add h.1 h'.1, p, p', add_zero]
  have := MeromorphicJets.surface_real (S := S)
  intro x _
  obtain ⟨t,m,h⟩ := loc x
  -- same cutoff as in PeriodBounds.SurfaceEnergy.MeromorphicJets.Cutoffs, without the cast
  obtain ⟨b,hz,ho,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ)
    (n := ⊤) (isOpen_interior (s := t)).isClosed_compl (isClosed_singleton (x := x))
    (disjoint_compl_left.mono_right (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr m)))
  refine ⟨b, ho.filter_mono (nhds_le_nhdsSet (mem_singleton x)), fun w hw =>
    ⟨hw.cut b.contMDiff, h _ (hw.cut b.contMDiff) ?_,
      hw.cut (contMDiff_const.sub b.contMDiff)⟩⟩
  intro y hy
  have k : y ∉ interior t := fun he => hy (interior_subset he)
  simp [(hz.filter_mono (nhds_le_nhdsSet k)).self_of_nhds]

open Metric

lemma Solution.at_tile (hu : Solution P a u) (c : Tile S) {K : Set ℂ}
    (hk : IsCompact K) (sub : K ⊆ c.source)
    (hv : Light v) (h : EqOn v 0 (c '' K)ᶜ)
    (good : (∀ z ∈ K, c z ∈ ocean P) ∨
      ((∀ᵐ z ∂volume.restrict K, c z ∈ ocean P) ∧
       (∀ᶠ t : ℝ in 𝓝[>] 1, ∀ z ∈ K, t • z ∈ c.source ∧ c (t • z) ∈ ocean P))) :
    paired u v = 0 := by
  have k := hk.image_of_continuousOn (c.continuousOn.mono sub)
  rw [(Light.lip hu.lip).paired_tile hv c hk sub (fun _ hx =>
    ⟨0, h.eventuallyEq_of_mem (k.isClosed.isOpen_compl.mem_nhds hx)⟩)]
  have off : EqOn (v ∘ c) 0 (c.source \ K) := by
    intro z hz
    apply h
    rintro ⟨y,hy,e⟩
    exact hz.2 ((c.injOn (sub hy) hz.1 e) ▸ hy)
  rcases good with quiet | ⟨ae,push⟩
  · have res := (hv c).ibp_stitch (t := 1) (f := u ∘ c) c.open_source hk sub off
      (fun z hz => by rw [one_smul]; exact hu.harmonic c z ⟨sub hz, quiet z hz⟩)
    simpa only [one_smul, woven] using res.2
  refine (hv c).radial c.open_source hk sub off (hu.lip c) ?_
    (push.mono fun t ht z hz => hu.harmonic c _ (ht z hz))
  filter_upwards [ae_restrict_mem hk.measurableSet, ae] with z hz hz'
  exact hu.harmonic c z ⟨sub hz,hz'⟩

lemma Solution.dry [Finite ι] (hu : Solution P a u) (hp : Legal P) (hv : Vanish P v) :
    paired u v = 0 := by
  refine (Light.lip hu.lip).localize hv fun x => ?_
  by_cases hx : x ∈ ocean P
  · let c := Tile.here x
    have h : x ∈ c.target := Tile.mem_here x
    obtain ⟨K,k,m,sub⟩ := exists_compact_subset (c.isOpen_inter_preimage hp.isOpen_ocean)
      (show c.symm x ∈ _ from ⟨c.map_target h, by simpa [c.right_inv h] using hx⟩)
    have im : c '' K ∈ 𝓝 x := by
      simpa only [c.map_nhds_eq (c.map_target h), c.right_inv h] using
        image_mem_map (m := c) (mem_interior_iff_mem_nhds.mp m)
    exact ⟨_, im, fun _ hg out => hu.at_tile c k (sub.trans inter_subset_left) hg.1 out
      (.inl fun _ hz => (sub hz).2)⟩
  obtain ⟨i, hi⟩ := not_forall_not.mp (mt mem_ocean.mpr hx)
  obtain ⟨d,hd,leg⟩ := hp.buffer
  have wide := leg.width hd i
  obtain ⟨R,lo,up⟩ := exists_between (show (P i).radius < ((P i).add d).radius by
    simpa using (P i).radius_strictMono hd)
  let p := P i
  let K := closedBall (0:ℂ) R \ ball 0 p.radius
  have k : IsCompact K := (isCompact_closedBall ..).diff isOpen_ball
  have m : closedBall 0 R ⊆ p.tile.source :=
    (closedBall_subset_closedBall up.le).trans wide.sound
  refine ⟨p.tile '' ball 0 R,
    (p.tile.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans m)).mem_nhds
      (image_mono (closedBall_subset_ball lo) hi), fun f hf off => ?_⟩
  -- as Width.read_ocean
  have ok (z : ℂ) (a : p.radius < ‖z‖) (b : ‖z‖ < (p.add d).radius) :
      z ∈ p.tile.source ∧ p.tile z ∈ ocean P := by
    have b' : z ∈ ball 0 (p.add d).radius := by simpa
    have hz := wide.sound (ball_subset_closedBall b')
    refine ⟨hz, mem_ocean.mpr fun j => ?_⟩
    obtain rfl|ne := eq_or_ne j i
    · exact mt ((hp.sound _).mem_disk hz).mp a.not_ge
    · exact disjoint_left.mp (wide.clear j ne) (mem_image_of_mem _ b')
  have kl (z : ℂ) (hz : z ∈ K) : p.radius ≤ ‖z‖ := by simpa using hz.2
  have ku (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ R := by simpa using hz.1
  refine hu.at_tile p.tile k (sdiff_subset.trans m) hf.1 ?_ (.inr ⟨?_,?_⟩)
  · intro y hy
    by_cases hm : y ∈ p.tile '' ball 0 R
    · obtain ⟨z,hz,rfl⟩ := hm
      apply hf.2 i
      refine p.core_subset_disk (mem_image_of_mem _ ?_)
      by_contra hn
      exact hy (mem_image_of_mem _ ⟨ball_subset_closedBall hz, hn⟩)
    · exact off hm
  · have ae : ∀ᵐ z : ℂ ∂volume, z ∉ sphere 0 p.radius := by
      simpa [ae_iff, Metric.sphere] using volume.addHaar_sphere (0:ℂ) p.radius
    filter_upwards [ae_restrict_mem k.measurableSet, ae_restrict_of_ae ae] with z hz hn
    exact (ok z ((kl z hz).lt_of_ne (fun e => hn (by simpa using e.symm)))
      ((ku z hz).trans_lt up)).2
  · have ev : ∀ᶠ t : ℝ in 𝓝[>] 1, t * R < (p.add d).radius :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (show 1 * R < _ by rwa [one_mul]))
    filter_upwards [self_mem_nhdsWithin, ev] with t ht ht'
    intro z hz
    have pos : 0 < t := zero_lt_one.trans ht
    apply ok <;> rw [norm_smul, Real.norm_of_nonneg pos.le]
    · exact (kl z hz).trans_lt (lt_mul_of_one_lt_left (p.radius_pos.trans_le (kl z hz)) ht)
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ku z hz) pos.le) ht'

theorem Solution.minimum [Finite ι] (hu : Solution P a u) (hp : Legal P)
    (hv : Light v) (h : ∀ i, EqOn v (fun _ => a i) (P i).disk) :
    total u ≤ total v := by
  have eq := hu.dry hp (v := v-u) ⟨hv.sub (.lip hu.lip), fun i x hx => by
    simp [hu.eq i hx, h i hx]⟩
  rw [paired, add_sub_cancel] at eq
  exact sub_nonneg.mp ((sub_eq_zero.mp eq).symm ▸
    (show 0 ≤ total (v-u) from ENNReal.toReal_nonneg))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
