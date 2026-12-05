module

public import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Degree.Deformation
import OAI.Yamabe.Degree.CokernelSpanning
import OAI.Yamabe.Degree.TransversePaths
import OAI.Yamabe.Degree.PathInvariance
import OAI.Yamabe.Gauge.OrbitSpace
import OAI.Yamabe.Degree.Families

namespace OAI

/-!
# Construction and properties of Fredholm degree

We use transverse approximation (Trans), conservation of signed counts
along transverse paths (Traversal), and stability of the setup under
small perturbation of families (Deform).
-/

set_option autoImplicit false

public section
noncomputable section

open Set Filter
open scoped Topology ContDiff
namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]

variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {x : X} {i : ℤ}
variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]

/-! ## Characterization -/

section
variable {f : X → Y} {K : Set X} {o : OrientationField a f}

omit [CompleteSpace X] in
theorem HomotopicData.degree_eq {d e : DegreeData a Y} (h : HomotopicData a b d e) :
    degree a b d.f d.isolatedSet d.orientation = degree a b e.f e.isolatedSet e.orientation := by
  unfold degree
  have he : HomotopicData a b d = HomotopicData a b e := by
    funext k
    exact propext ⟨h.symm.trans, h.trans⟩
  change Classical.epsilon (fun n => ∃ k, HomotopicData a b d k ∧ _) = _
  rw [he]

theorem OrientedEquation.degree_eq (h : OrientedEquation a b f K o) (hr : RegularZero f K) :
    degree a b f K o = signedCount a f K o := by
  let d : DegreeData a Y := ⟨f, K, o⟩
  let p := fun n => ∃ k : DegreeData a Y, HomotopicData a b d k ∧ RegularZero k.f k.isolatedSet ∧
    n = signedCount a k.f k.isolatedSet k.orientation
  have hex : ∃ n, p n := ⟨_, d, HomotopicData.refl h, hr, rfl⟩
  change Classical.epsilon p = _
  obtain ⟨k, hk, hk', he⟩ := Classical.epsilon_spec hex
  rw [he]
  obtain ⟨c, h0, h1, hc, hs⟩ := hk.exists_transverse hr hk'
  have himp := hc.signedCount_eq hs
  rw [h0, h1] at himp
  exact (himp hr hk').symm

theorem OrientedEquation.degree_empty (h : OrientedEquation a b f ∅ o) :
    degree a b f ∅ o = 0 := by
  rw [h.degree_eq (fun _ hx => hx.elim)]
  simp [signedCount]

theorem OrientedEquation.degree_single (h : OrientedEquation a b f K o) (hr : RegularZero f K)
    (hx : x ∈ K) (hs : ∀ y ∈ K, a.orbitProjection y = a.orbitProjection x) :
    degree a b f K o = weight a f o x := by
  have he : a.orbitProjection '' K = {a.orbitProjection x} := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩; exact hs y hy
    · exact singleton_subset_iff.mpr ⟨x, hx, rfl⟩
  have hb : Set.BijOn a.orbitProjection {x} (a.orbitProjection '' K) := by
    rw [he]; exact bijOn_singleton.mpr rfl
  rw [h.degree_eq hr, h.signedCount_eq hr hb]
  simp

private theorem HomotopicData.scale_main {d e : DegreeData a Y} (h : HomotopicData a b d e) (s : ℤˣ) :
    HomotopicData a b ⟨d.f, d.isolatedSet, s • d.orientation⟩ ⟨e.f, e.isolatedSet, s • e.orientation⟩ := by
  obtain ⟨p, rfl, rfl, hp⟩ := h
  exact ⟨fun t => ⟨(p t).f, (p t).isolatedSet, s • (p t).orientation⟩, rfl, rfl,
    fun t ht => (hp.familyAt t ht).mono fun _ hu => hu.smul s, hp.smooth⟩

theorem OrientedEquation.degree_smul (h : OrientedEquation a b f K o) (s : ℤˣ) :
    degree a b f K (s • o) = (s : ℤ) * degree a b f K o := by
  obtain ⟨e, he, hr⟩ := HomotopicData.mk_exists_regular ⟨f, K, o⟩ h
  have he' := he.valid_right
  have hm : degree a b f K (s • o) = degree a b e.f e.isolatedSet (s • e.orientation) :=
    (he.scale_main s).degree_eq
  rw [hm, show degree a b f K o = degree a b e.f e.isolatedSet e.orientation from he.degree_eq,
    he'.degree_eq hr, (he'.smul s).degree_eq hr]
  simp only [signedCount, finsum_mem_eq_finite_toFinset_sum _ (he'.finite hr),
    weight_smul, Finset.mul_sum]

end

/-! ## Irrelevance of orientation values away from zeros -/

section
variable {f : X → Y} {K : Set X} {o : OrientationField a f}

omit [CompleteSpace X] in
private theorem link_orient (h : OrientedEquation a b f K o) {o' : OrientationField a f}
    (h' : OrientedEquation a b f K o') (he : ∀ x ∈ K, o x = o' x) :
    HomotopicData a b ⟨f, K, o⟩ ⟨f, K, o'⟩ := by
  -- Orientations agree near K by continuity, so we may switch at
  -- the endpoint without affecting the family conditions.
  let u := fun t : ℝ => if t = 1 then o' else o
  refine ⟨fun t => ⟨f, K, u t⟩, by simp [u], by simp [u], ?_, h.smoothPath_const.smooth⟩
  refine fun _ _ => Eventually.of_forall fun t =>
    ⟨(h.toIsolatedLocus.const t), h.aGood, h.bGood, h.equiv, fun x hx => ?_⟩
  have he' : ∀ᶠ y in 𝓝 x, ∀ r, o y = u r y := by
    filter_upwards [((h.soundAt hx).plim.eventually_eq_iff (h'.soundAt hx).plim)]
      with y hy r
    dsimp only [u]
    by_cases hr : r = 1
    · rw [ite_eq_left hr]; exact hy.mpr (he x hx)
    · rw [ite_eq_right hr]
  have ht := continuous_snd.tendsto (t, x)
  filter_upwards [(h.const t).sound x hx, (h'.const t).sound x hx,
    (ht.eventually he').eventually_nhds] with z hz hz' hez
  refine ⟨hz.familyC, hz.fredholm, hz.index, ?_, ?_⟩
  · dsimp only [u]
    by_cases hz1 : z.1 = 1
    · rw [ite_eq_left hz1]; exact hz'.respects
    · rw [ite_eq_right hz1]; exact hz.respects
  · rw [← hez.self_of_nhds]
    exact hz.plim.congr (hez.mono fun w hw => hw _)

omit [CompleteSpace X] in
theorem OrientedEquation.degree_congr (h : OrientedEquation a b f K o) {o' : OrientationField a f}
    (h' : OrientedEquation a b f K o') (he : ∀ x ∈ K, o x = o' x) :
    degree a b f K o = degree a b f K o' :=
  (link_orient h h' he).degree_eq

end

/-! ## Invariance under continuous deformation

Nearby fibers can actually be linked by a smooth path: interpolate the
equations and apply Deform to persist the other data, using uniqueness
to identify endpoints.
-/

section
variable {f : P → X → Y} {K : P → Set X} {o : ∀ p, OrientationField a (f p)} {p : P}

omit [CompleteSpace X] in
private theorem link_endpoint {f' : P → X → Y} {K' : P → Set X}
    {o' : ∀ q, OrientationField a (f' q)}
    (h : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f K o q)
    (h' : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f' K' o' q)
    (hf : f = f')
    (he : (⟨f p, K p, o p⟩ : DegreeData a Y) = ⟨f' p, K' p, o' p⟩) :
    ∀ᶠ q in 𝓝 p, HomotopicData a b ⟨f q, K q, o q⟩ ⟨f' q, K' q, o' q⟩ := by
  subst f'
  obtain ⟨_, hk, ho⟩ := DegreeData.mk.inj he
  have ho' : o p = o' p := eq_of_heq ho
  filter_upwards [h, h', IsolatedFamilyAt.eventually_eq (h.mono fun _ hr => hr.toIsolatedFamilyAt)
    (h'.mono fun _ hr => hr.toIsolatedFamilyAt) hk,
    OrientedFamilyAt.eventually_orient_eq h h' hk (fun _ _ => by rw [ho'])]
    with q hq hq' hkq hoq
  rw [← hkq]
  refine link_orient hq.valid ?_ (fun x hx => (hoq x hx).self_of_nhds)
  rw [hkq]
  exact hq'.valid

private def interpolate (f : P → X → Y) (p : P) (z : P × ℝ) (x : X) : Y :=
  f p x + z.2 • (f z.1 x - f p x)

private theorem deform_interp (h : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f K o q) :
    ∃ (L : P × ℝ → Set X) (u : ∀ z, OrientationField a (interpolate f p z)),
      (∀ t, (⟨interpolate f p (p,t), L (p,t), u (p,t)⟩ : DegreeData a Y) = ⟨f p, K p, o p⟩) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (p,t), OrientedFamilyAt a b (interpolate f p) L u z := by
  have hp := h.self_of_nhds
  let F := interpolate f p
  have hF (t : ℝ) : F (p,t) = f p := funext fun x => by simp [F, interpolate]
  let v := fun t => reorient (o p) (F (p,t))
  have hv (t : ℝ) : OrientedFamilyAt a b (fun r => F (p,r)) (fun _ => K p) v t := by
    apply (hp.valid.const t).congr
    refine Eventually.of_forall fun r => ?_
    dsimp only [v]
    rw [hF, reorient_self]
  have he (t : ℝ) : ∀ᶠ z in 𝓝 (p,t), Equivariant a b (F z) := by
    filter_upwards [(continuous_fst.tendsto (p,t)).eventually h] with z hz g x
    dsimp only [F, interpolate]
    rw [hp.equiv, hz.equiv, map_add, map_smul, map_sub]
  have hc (t : ℝ) (x : X) (hx : x ∈ K p) : SmoothFamilyNear F (p,t) x := by
    have hc0 : SmoothFamilyNear f p x := (hp.sound x hx).mono fun _ hy => hy.familyC
    have h₁ : SmoothFamilyNear (fun _ => f p) (p,t) x :=
      hc0.comp_param (g := fun _ => p) (Eventually.of_forall fun _ => continuousAt_const)
    have h₂ : SmoothFamilyNear (fun z : P × ℝ => f z.1) (p,t) x :=
      hc0.comp_param (Eventually.of_forall fun _ => continuousAt_fst)
    have h₃ : SmoothFamilyNear (fun z : P × ℝ => fun _ => z.2) (p,t) x :=
      SmoothFamilyNear.const _ (Eventually.of_forall fun _ => continuousAt_snd)
    have hg : ContDiff ℝ ∞ (fun z : Y × Y × ℝ => z.1 + z.2.2 • (z.2.1 - z.1)) :=
      contDiff_fst.add (contDiff_snd.snd.smul (contDiff_snd.fst.sub contDiff_fst))
    exact (h₁.prodMk (h₂.prodMk h₃)).post hg
  obtain ⟨L, hL, hf⟩ := exists_deform_prod (p := p) (f := F)
    (s := Icc (0 : ℝ) 1) isCompact_Icc (fun _ _ => Eventually.of_forall hv)
    (fun t _ => he t) (fun t _ => hc t)
  refine ⟨L, _, fun t => ?_, hf⟩
  dsimp only [v]
  rw [hL, reorient_self]
  change (⟨F (p,t), K p, reorient (o p) (F (p,t))⟩ : DegreeData a Y) = _
  rw [hF, reorient_self]

-- Vertical smoothness of an affine interpolation implies joint
-- smoothness: recover both coefficients from two samples.
omit [CompleteSpace X] [CompleteSpace Y] in
private theorem smooth_affine (A B : X → Y) {t : ℝ} (h :
    ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ (fun x => A x + s • B x) x) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => A z.2 + z.1 • B z.2) (t,x) := by
  have ht := h.self_of_nhds
  have hn : ∀ᶠ s in 𝓝[≠] t, s ≠ t := self_mem_nhdsWithin
  obtain ⟨s, hst, hs⟩ := (hn.and (h.filter_mono nhdsWithin_le_nhds)).exists
  have hb : ContDiffAt ℝ ∞ B x := by
    apply ((hs.sub ht).const_smul (s - t)⁻¹).congr_of_eventuallyEq
    refine Eventually.of_forall fun y => ?_
    dsimp only
    rw [add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hst)]
  have ha : ContDiffAt ℝ ∞ A x := by
    apply (ht.sub (hb.const_smul t)).congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => (add_sub_cancel_right ..).symm
  exact (ha.comp (t,x) contDiffAt_snd).add (contDiffAt_fst.smul (hb.comp (t,x) contDiffAt_snd))

omit [TopologicalSpace P] [CompleteSpace X] [CompleteSpace Y] in
private theorem interp_path {q : P} {k : ℝ → Set X}
    {v : ∀ t, OrientationField a (interpolate f p (q,t))}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t,
      OrientedFamilyAt a b (fun r => interpolate f p (q,r)) k v s) :
    SmoothPath a b (fun r => interpolate f p (q,r)) k v := by
  refine ⟨h, fun t ht y hy => ?_⟩
  filter_upwards [((h t ht).self_of_nhds.sound y hy).eventually_nhds] with z hz
  apply smooth_affine (f p) (fun x => f q x - f p x)
  have ht' : Tendsto (fun s => (s, z.2)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht'.eventually hz] with s hs using hs.familyC.1

theorem eventually_linked {p : P} (h : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f K o q) :
    ∀ᶠ q in 𝓝 p, HomotopicData a b ⟨f p, K p, o p⟩ ⟨f q, K q, o q⟩ := by
  obtain ⟨L, u, he, hf⟩ := deform_interp h
  -- Compare endpoint slices of the interpolation with original families.
  have hend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b (fun r => interpolate f p (r,t)) (fun r => L (r,t))
        (fun r => u (r,t)) q := by
    have hc : Continuous (fun r : P => (r,t)) := continuous_id.prodMk continuous_const
    exact ((hc.tendsto p).eventually (hf t ht)).mono fun _ hq =>
      hq.comp (r := fun r => (r,t)) hc
  have h0 := link_endpoint (hend 0 (left_mem_Icc.mpr zero_le_one))
    (Eventually.of_forall h.self_of_nhds.valid.const) (by funext q x; simp [interpolate]) (he 0)
  have h1 := link_endpoint (hend 1 (right_mem_Icc.mpr zero_le_one)) h
    (by funext q x; simp [interpolate]) (he 1)
  -- For q near p the interpolation over q is itself a family.
  have hU : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (q,t),
      OrientedFamilyAt a b (interpolate f p) L u z :=
    (UpperCompact.const p isCompact_Icc).eventually_forall fun t ht =>
      (hf t ht).eventually_nhds
  filter_upwards [h0, h1, hU] with q hq0 hq1 hq
  refine hq0.symm.trans (HomotopicData.trans ?_ hq1)
  refine (interp_path (k := fun t => L (q,t)) (v := fun t => u (q,t)) ?_).linked
  intro t ht
  have hc : Continuous (Prod.mk q : ℝ → _) := continuous_const.prodMk continuous_id
  exact ((hc.tendsto t).eventually (hq t ht)).mono fun _ hs => hs.comp hc

theorem family_linked [PreconnectedSpace P] (h : ∀ q, OrientedFamilyAt a b f K o q) (p q : P) :
    HomotopicData a b ⟨f p, K p, o p⟩ ⟨f q, K q, o q⟩ := by
  have hc : IsLocallyConstant (fun r => HomotopicData a b ⟨f p, K p, o p⟩ ⟨f r, K r, o r⟩) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun _ =>
      (eventually_linked (Eventually.of_forall h)).mono fun _ hs =>
        propext ⟨fun hl => hl.trans hs.symm, fun hl => hl.trans hs⟩
  exact Eq.mp (hc.apply_eq_of_preconnectedSpace p q) (HomotopicData.refl (h p).valid)

theorem eventually_degree_eq {p : P} (h : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f K o q) :
    ∀ᶠ q in 𝓝 p, degree a b (f q) (K q) (o q) = degree a b (f p) (K p) (o p) :=
  (eventually_linked h).mono fun _ hq => hq.degree_eq.symm

theorem family_degree_eq [PreconnectedSpace P] (h : ∀ q, OrientedFamilyAt a b f K o q) (p q : P) :
    degree a b (f p) (K p) (o p) = degree a b (f q) (K q) (o q) :=
  (family_linked h p q).degree_eq

end

/-! ## Additivity

Use a jointly transverse perturbation for a union of isolated solution sets.
Persist the isolated solution sets separately; they stay disjoint. Then reduce
by invariance to additivity of signed counts.
-/

private theorem add_frequent {f : P → X → Y} {K L : P → Set X} {o : ∀ p, OrientationField a (f p)}
    {p : P}
    (h : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f K o q)
    (h' : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f L o q)
    (hd : Disjoint (K p) (L p))
    (hr : ∃ᶠ q in 𝓝 p, RegularZero (f q) (K q ∪ L q)) :
    degree a b (f p) (K p ∪ L p) (o p) =
      degree a b (f p) (K p) (o p) + degree a b (f p) (L p) (o p) := by
  have hp := h.self_of_nhds
  have hp' := h'.self_of_nhds
  have hs : ∀ᶠ q in 𝓝 p, ∀ z ∈ a.orbitProjection '' K q, z ∉ a.orbitProjection '' L q := by
    have := hp.aGood.metrizableSpace
    apply hp.upper.eventually_forall
    rintro _ ⟨x, hx, rfl⟩
    apply hp'.upper.nhds_notMem
    rw [isolatedLocus_q_image hp'.toIsolatedLocus]
    exact disjoint_left.mp hd hx
  have hu := (h.and h').mono fun _ hq => hq.1.union hq.2
  -- Pass to a regular parameter where all three degrees are unchanged
  -- and additivity follows from the signed count formula.
  obtain ⟨q, hrq, ⟨hq, hq', hsq⟩, hk, hl, he⟩ := (hr.and_eventually (
    (h.and (h'.and hs)).and <|
    (eventually_degree_eq h).and <|
    (eventually_degree_eq h').and <|
    eventually_degree_eq hu)).exists
  have hrk : RegularZero (f q) (K q) := fun x hx => hrq x (Or.inl hx)
  have hrl : RegularZero (f q) (L q) := fun x hx => hrq x (Or.inr hx)
  rw [← he, ← hk, ← hl, (hq.union hq').valid.degree_eq hrq, hq.valid.degree_eq hrk,
    hq'.valid.degree_eq hrl]
  unfold signedCount
  rw [image_union]
  exact finsum_mem_union (disjoint_left.mpr (fun _ => hsq _)) (hq.valid.finite hrk)
    (hq'.valid.finite hrl)

section
variable {f : X → Y} {K : Set X} {o : OrientationField a f}

theorem OrientedEquation.degree_union {K' : Set X} (h : OrientedEquation a b f K o)
    (h' : OrientedEquation a b f K' o) (hd : Disjoint K K') :
    degree a b f (K ∪ K') o = degree a b f K o + degree a b f K' o := by
  obtain ⟨n, F, rfl, he, hs, hr⟩ := (h.union h').exists_joint
  obtain ⟨k, rfl, hk⟩ := h.deform (Eventually.of_forall he)
    (fun x hx => (hs x (Or.inl hx)).mono fun _ hz => SmoothFamilyAt.of_contDiffAt hz)
  obtain ⟨l, rfl, hl⟩ := h'.deform (Eventually.of_forall he)
    (fun x hx => (hs x (Or.inr hx)).mono fun _ hz => SmoothFamilyAt.of_contDiffAt hz)
  have := Transversality.residual_neBot (0 : Fin n → ℝ)
  have ht := family_transverse ((hk.and hl).mono fun _ hq => hq.1.union hq.2) hs hr
  simpa only [reorient_self] using add_frequent hk hl hd (ht.frequently.filter_mono inf_le_left)

theorem OrientedEquation.degree_partition (h : OrientedEquation a b f K o) {ι : Type*} (s : ι → Set X)
    (hv : ∀ i, IsolatedLocus a f (s i)) (hd : Pairwise fun i j => Disjoint (s i) (s j))
    (he : K = ⋃ i, s i) :
    degree a b f K o = ∑ᶠ i, degree a b f (s i) o := by
  classical
  have sub (i : ι) : s i ⊆ K := he.symm ▸ subset_iUnion s i
  have hs (i : ι) := h.subset (hv i) (sub i)
  have hempty := OrientedEquation.empty h.aGood h.bGood h.equiv o
  have add (t : Finset ι) :
      OrientedEquation a b f (⋃ i ∈ t, s i) o ∧
        degree a b f (⋃ i ∈ t, s i) o = ∑ i ∈ t, degree a b f (s i) o := by
    induction t using Finset.induction_on with
    | empty =>
      simp [hempty, hempty.degree_empty]
    | @insert i t hi ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
      have hdisj : Disjoint (s i) (⋃ j ∈ t, s j) :=
        disjoint_iUnion_right.mpr fun _ => disjoint_iUnion_right.mpr fun hj =>
          hd (ne_of_mem_of_not_mem hj hi).symm
      rw [(hs i).degree_union ih.1 hdisj, ih.2]
      exact ⟨(hs i).union ih.1, rfl⟩
  -- By compactness only finitely many pieces are nonempty.
  obtain ⟨t, ht⟩ := finite_isolatedLocus_cover h.toIsolatedLocus s hv he.subset
  have hc : K = ⋃ i ∈ t, s i := ht.antisymm (iUnion₂_subset fun i _ => sub i)
  rw [hc, (add t).2]
  refine (finsum_eq_sum_of_support_subset _ ?_).symm
  intro i hi
  have hne : (s i).Nonempty := nonempty_iff_ne_empty.mpr fun h0 =>
    hi (by dsimp only; rw [h0, hempty.degree_empty])
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj, hx'⟩ := mem_iUnion₂.mp (ht (sub i hx))
  have hij : i = j := by_contra fun h => disjoint_left.mp (hd h) hx hx'
  exact hij.symm ▸ hj

end

/-! ## Absolute degree -/

section
variable {f : X → Y} {K : Set X}

theorem FredholmEquation.absoluteDegree_eq (hf : FredholmEquation a b f 0) (hor : Orientable a b f)
    (hK : IsolatedLocus a f K) {o : OrientationField a f} (ho : ContinuousOrientation a f o) :
    absoluteDegree a b f K = (degree a b f K o).natAbs := by
  have hex : ∃ n, ∃ o, ContinuousOrientation a f o ∧ (degree a b f K o).natAbs = n :=
    ⟨_, o, ho, rfl⟩
  obtain ⟨o', ho', he⟩ := Classical.epsilon_spec hex
  obtain ⟨s, rfl⟩ := ho.uniq ho'
  unfold absoluteDegree
  rw [← he, (hf.valid hor ho hK).degree_smul, Int.natAbs_mul, Int.units_natAbs, one_mul]

theorem FredholmEquation.absoluteDegree_empty (hf : FredholmEquation a b f 0)
    (hor : Orientable a b f) :
    absoluteDegree a b f ∅ = 0 := by
  obtain ⟨o, ho⟩ := hf.exists_orient
  have hK := IsolatedLocus.empty a f
  rw [hf.absoluteDegree_eq hor hK ho, (hf.valid hor ho hK).degree_empty]
  rfl

theorem FredholmEquation.absoluteDegree_single (hf : FredholmEquation a b f 0)
    (hor : Orientable a b f)
    (hK : IsolatedLocus a f K) (hr : RegularZero f K)
    (hx : x ∈ K) (hs : ∀ y ∈ K, a.orbitProjection y = a.orbitProjection x) :
    absoluteDegree a b f K = 1 := by
  obtain ⟨o, ho⟩ := hf.exists_orient
  rw [hf.absoluteDegree_eq hor hK ho, (hf.valid hor ho hK).degree_single hr hx hs]
  exact Int.units_natAbs _

theorem FredholmEquation.absoluteDegree_one_piece (hf : FredholmEquation a b f 0)
    (hor : Orientable a b f)
    (hK : IsolatedLocus a f K) {ι : Type*} (s : ι → Set X)
    (hv : ∀ i, IsolatedLocus a f (s i)) (hd : Pairwise fun i j => Disjoint (s i) (s j))
    (he : K = ⋃ i, s i) (j : ι)
    (hz : ∀ i, i ≠ j → absoluteDegree a b f (s i) = 0) :
    absoluteDegree a b f K = absoluteDegree a b f (s j) := by
  obtain ⟨o, ho⟩ := hf.exists_orient
  have hnon (i : ι) (hi : i ≠ j) : degree a b f (s i) o = 0 :=
    Int.natAbs_eq_zero.mp ((hf.absoluteDegree_eq hor (hv i) ho).symm.trans (hz i hi))
  rw [hf.absoluteDegree_eq hor hK ho, hf.absoluteDegree_eq hor (hv j) ho,
    (hf.valid hor ho hK).degree_partition s hv hd he, finsum_eq_single _ j hnon]

end

section
variable {f : P → X → Y} {K : P → Set X}

theorem family_absoluteDegree_lc
    (hf : ∀ p, FredholmEquation a b (f p) 0) (hc : ∀ p x, SmoothFamilyAt f p x)
    (hK : ∀ p, IsolatedFamilyAt a f K p) (hp : ∀ p, Orientable a b (f p)) :
    IsLocallyConstant (fun p => absoluteDegree a b (f p) (K p)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
  obtain ⟨u⟩ : Nonempty (linearization a (f p) 0).Orientation := inferInstance
  obtain ⟨o, ho, _⟩ := family_exists_sound_local hf hc hp p 0 u
  have hfam : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f K o q := by
    filter_upwards [ho.eventually_nhds] with q hq
    exact ⟨hK q, (hf q).aGood, (hf q).bGood, (hf q).equiv,
      fun x _ => ((continuous_fst.tendsto (q,x)).eventually hq).mono fun _ hz => hz _⟩
  have he : ∀ᶠ q in 𝓝 p, absoluteDegree a b (f q) (K q) = (degree a b (f q) (K q) (o q)).natAbs :=
    ho.mono fun q hq => (hf q).absoluteDegree_eq (hp q) (hK q).toIsolatedLocus
      (fun x => (hq x).soundAt.plim)
  filter_upwards [he, eventually_degree_eq hfam] with q hq hq'
  exact hq.trans ((congrArg Int.natAbs hq').trans he.self_of_nhds.symm)

theorem family_absoluteDegree [PreconnectedSpace P]
    (hf : ∀ p, FredholmEquation a b (f p) 0) (hc : ∀ p x, SmoothFamilyAt f p x)
    (hK : ∀ p, IsolatedFamilyAt a f K p) (p q : P) (hp : Orientable a b (f p)) :
    absoluteDegree a b (f p) (K p) = absoluteDegree a b (f q) (K q) :=
  IsLocallyConstant.apply_eq_of_preconnectedSpace
    (family_absoluteDegree_lc hf hc hK (fun r => (family_orientable hf hc p r).mp hp)) p q

end

end Yamabe.Degree

end
end
end OAI
