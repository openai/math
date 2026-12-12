module

public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Finsupp.Encodable
public import OAI.NumberTheory.Transcendence.Geo.An.ImageDensity
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
public import Mathlib.Topology.Maps.Proper.Basic
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Analytic.Montel
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Large subsets and removable singularities

A "large" set here is dense and so big that holomorphic discs centered there are contained
in it off a countable set of parameters. Applications include dense holomorphic preimages
of Zariski opens and countable intersections of such.

Such sets are locally connected around every point of the ambient complex
manifold (including every point in the potential boundary). We obtain a
continuous extension theorem for lifts along finite proper maps. When the
lift is holomorphic on a large open, so is the extension (for targets that
are complex point spaces).
-/

noncomputable section

open AlgebraicGeometry Filter Metric Set Topology
open CategoryTheory hiding IsConnected IsDiscrete IsPreconnected

namespace OAI.NumberTheory.Transcendence.Analytic

variable {M : Type*} [TopologicalSpace M] [Plots M] {S : Set M}

public structure HolLarge (S : Set M) : Prop where
  dense : Dense S
  curve {r : ℝ} (hr : 0 < r) {g : ℂ → M}
      (hg : ∀ z ∈ ball 0 r, HolAt g z) (hg0 : g 0 ∈ S) :
    (ball 0 r \ g ⁻¹' S).Countable

namespace HolLarge

public theorem iInter {ι : Sort*} [Countable ι] {S : ι → Set M}
    (h : ∀ i, HolLarge (S i)) (hd : Dense (⋂ i, S i)) : HolLarge (⋂ i, S i) := by
  refine ⟨hd, fun {r} hr {g} hg hg0 => ?_⟩
  simp only [preimage_iInter, sdiff_eq, compl_iInter, inter_iUnion]
  exact countable_iUnion fun i => (h i).curve hr hg (mem_iInter.mp hg0 i)

private theorem scheme_countable {X : Scheme.{0}} {r : ℝ} (hr : 0 < r)
    {g : ℂ → X.pt ℂ} (hg : ∀ z ∈ ball 0 r, HolAt g z) {U : Set X}
    (ho : IsOpen U) (hg0 : (g 0).support ∈ U) :
    (ball 0 r \ {z | (g z).support ∈ U}).Countable := by
  let B : Set ℂ := ball 0 r
  have : CManifold B := cManifold_subtype isOpen_ball
  have : PreconnectedSpace B := Subtype.preconnectedSpace (convex_ball ..).isPreconnected
  have hd := Scheme.pt.dense_hol_preimage (p := g ∘ ((↑) : B → ℂ))
    (fun x => (hg _ x.2).comp regAt_subtype_val) ho ⟨⟨0, mem_ball_self hr⟩, hg0⟩
  apply (isLindelof_iff_lindelofSpace.mpr inferInstance).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  rintro x ⟨hx, -⟩
  obtain ⟨A, _, i, _, y, hy⟩ := (g x).exists_affine
  have : Nonempty ((Sp A).pt ℂ) := ⟨y⟩
  let e := i.ptOpenChart
  have hy' : g x ∈ e.target := i.ptOpenChart_target ▸ (show _ ∈ range i.pt from ⟨_, hy⟩)
  obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds hx)
    ((hg x hx).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hy')))
  obtain ⟨⟨w, _⟩, hw, hwU⟩ := hd.inter_open_nonempty _
    (isOpen_ball.preimage continuous_subtype_val) ⟨⟨x, hx⟩, mem_ball_self ha⟩
  let q := e.symm ∘ g
  have key {z} (hz : z ∈ ball x a) : i (q z).support = (g z).support :=
    congrArg Scheme.pt.support (e.right_inv (hsub hz).2)
  obtain ⟨-, ⟨s, rfl⟩, hs, hsu⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show (q w).support ∈ i ⁻¹' U by rw [mem_preimage, key hw]; exact hwU)
      (ho.preimage i.continuous)
  have an : AnalyticOnNhd ℂ (fun z => (q z).toRingHom s) (ball x a) := fun z hz =>
    ((Sp.regAt_toRingHom_apply _ _).comp
      ((e.symm_regAt (hsub hz).2).comp (hg z (hsub hz).1))).analyticAt
  rw [inf_principal_eq_bot]
  by_contra hf
  refine (Sp.complex_support_mem ..).mp hs
    (an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball ..).isPreconnected (mem_ball_self ha) ?_ hw)
  intro he
  apply hf
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x ha), he] with z hz hz' hb
  refine hb.2 ?_
  rw [mem_ofPred, ← key hz]
  exact hsu ((Sp.complex_support_mem ..).mpr hz')

/-- A dense holomorphic preimage of a Zariski open set is large.
For a connected manifold source, density follows from nonemptiness
(`Scheme.pt.dense_hol_preimage`). -/
public theorem scheme_preimage {X : Scheme.{0}} {f : M → X.pt ℂ} (hf : ∀ x, HolAt f x)
    {U : Set X} (ho : IsOpen U) (hd : Dense {x | (f x).support ∈ U}) :
    HolLarge {x | (f x).support ∈ U} :=
  ⟨hd, fun hr _ hg hg0 => scheme_countable hr (fun z hz => (hf _).comp (hg z hz)) ho hg0⟩

/-! ### Local connectedness -/

-- Variant of the punctured-ball argument in Geo.An.SNCConnected.
private theorem connected_ball {r : ℝ} (hr : 0 < r) {s : Set ℂ}
    (hs : (ball 0 r \ s).Countable) :
    IsConnected (ball 0 r ∩ s) := by
  let e : OpenPartialHomeomorph ℂ ℂ := .univBall 0 r
  have he : e.source = univ := OpenPartialHomeomorph.univBall_source ..
  have hb : range e = ball 0 r := by
    rw [← image_univ, ← he, e.image_source_eq_target]
    exact OpenPartialHomeomorph.univBall_target _ hr
  suffices h : IsConnected (ball 0 r ∩ (ball 0 r \ s)ᶜ) by
    simpa only [← sdiff_eq, sdiff_sdiff_right_self] using h
  nth_rw 1 [← hb]
  rw [inter_comm, ← image_preimage_eq_inter_range, preimage_compl]
  exact ((hs.preimage (injOn_univ.mp (he ▸ e.injOn))).isPathConnected_compl_of_one_lt_rank
    (by simp) |>.image (OpenPartialHomeomorph.continuous_univBall _ _)).isConnected

private theorem connected_chart (h : HolLarge S) (n : ℕ) (c : Cn n) (r : ℝ) (hr : 0 < r)
    (g : Cn n → M) (hg : ∀ x ∈ ball c r, HolAt g x) (hc : g c ∈ S) :
    IsConnected (g '' ball c r ∩ S) := by
  refine ⟨⟨_, ⟨_, mem_ball_self hr, rfl⟩, hc⟩, isPreconnected_of_forall (g c) ?_⟩
  rintro _ ⟨⟨x, hx, rfl⟩, hxS⟩
  obtain ⟨R, hR, hRx⟩ : ∃ R > 1, R * dist x c < r := by
    have ev : ∀ᶠ R in 𝓝[>] (1 : ℝ), R * dist x c < r :=
      (continuousAt_id.mul continuousAt_const).continuousWithinAt.eventually
        (eventually_lt_nhds (by rwa [Pi.mul_apply, id_eq, one_mul]))
    exact (eventually_mem_nhdsWithin.and ev).exists
  let l (z : ℂ) := c + z • (x - c)
  have hl : MapsTo l (ball 0 R) (ball c r) := by
    intro z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mem_ball_zero_iff.mp hz).le dist_nonneg) hRx
  have hol (z) (hz : z ∈ ball 0 R) : HolAt (g ∘ l) z :=
    (hg _ (hl hz)).comp (by unfold l; fun_prop)
  have hpos := zero_lt_one.trans hR
  have hconn := connected_ball hpos (h.curve hpos hol (by simpa [l]))
  refine ⟨_, ?_, ?_, ?_, (hconn.image (g ∘ l) (fun z hz =>
    (hol _ hz.1).continuousAt.continuousWithinAt)).2⟩
  · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨⟨_, hl hz, rfl⟩, hz'⟩
  · refine ⟨0, ?_⟩; simp [mem_ball, l, hpos, hc]
  · refine ⟨1, ?_⟩; simp [mem_ball, l, (show 1 < R from hR), hxS]

variable [CManifold M]

public theorem locally_connected (h : HolLarge S) (x : M) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ IsConnected (U ∩ S) := by
  obtain ⟨n, e, hx⟩ := CManifold.exists_dim x
  have ht := e.map_source hx
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht)
    ((e.symm.continuousAt ht).preimage_mem_nhds (show V ∈ _ by rwa [e.left_inv hx])))
  obtain ⟨_, ⟨c, hc, rfl⟩, hcS⟩ := h.dense.inter_open_nonempty _
    (e.symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (half_le_self hr.le)).trans (hb.trans inter_subset_left)))
    ⟨_, _, mem_ball_self (half_pos hr), rfl⟩
  have hsub := (ball_half_subset _ hc).trans hb
  exact ⟨_, e.symm.isOpen_image_of_subset_source isOpen_ball (hsub.trans inter_subset_left),
    ⟨_, by rw [mem_ball, dist_comm]; exact hc, e.left_inv hx⟩,
    image_subset_iff.mpr (hsub.trans inter_subset_right),
    h.connected_chart _ _ _ (half_pos hr) _ (fun _ hz => e.symm_regAt (hsub hz).1) hcS⟩

end HolLarge

/-! ### Extension along finite proper maps -/

section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A general topological extension principle. -/
public theorem extends_lift_finite_proper [T2Space Y]
    {S : Set X} (hd : Dense S)
    (hl : ∀ x : X, ∀ {A}, A ∈ 𝓝 x →
      ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ A ∧ IsConnected (U ∩ S))
    {p : Y → Z} (hp : IsProperMap p) (hfin : ∀ z, (p ⁻¹' {z}).Finite)
    {f : X → Z} (hf : Continuous f) {g : S → Y} (hg : Continuous g)
    (hw : ∀ x, p (g x) = f x) :
    ∃ l : X → Y, Continuous l ∧ (∀ x, p (l x) = f x) ∧ ∀ x : S, l x = g x := by
  -- Choose, at every point, a limit point of g. This map l extends g.
  let F (x : X) := comap ((↑) : S → X) (𝓝 x)
  have ex (x : X) : ∃ y, p y = f x ∧ MapClusterPt y (F x) g := by
    have : (F x).NeBot := hd.isDenseInducing_val.comap_nhds_neBot x
    apply hp.clusterPt_of_mapClusterPt
    rw [MapClusterPt, map_map, show p ∘ g = f ∘ (↑) from funext hw]
    exact (hf.continuousAt.tendsto.comp tendsto_comap).mapClusterPt
  choose l hlp hc using ex
  have he (x : S) : l x = g x := by
    by_contra ne
    have ht : Tendsto g (F x) (𝓝 (g x)) := by
      rw [show F x = 𝓝 x from (nhds_subtype ..).symm]
      exact hg.continuousAt
    exact (hc x).ne ((disjoint_nhds_nhds.mpr ne).mono_right ht).eq_bot
  refine ⟨l, continuous_def.mpr (fun W hW => isOpen_iff_mem_nhds.mpr ?_), hlp, he⟩
  intro x hx
  -- On an open neighborhood A of x with connected intersection with S,
  -- l lands in two disjoint opens U and V ∩ W, separating l x from the
  -- rest of its fiber.
  obtain ⟨U, V, hU, hV, hsub, hxV, hdis⟩ :=
    ((hfin (f x)).sdiff (t := {l x})).isCompact.separation_of_notMem (x := l x)
      (fun h => h.2 rfl)
  have hmem : U ∪ (V ∩ W) ∈ comap p (𝓝 (f x)) := hp.isClosedMap.comap_nhds_le <|
    (hU.union (hV.inter hW)).mem_nhdsSet.mpr (by
      intro y hy
      by_cases e : y = l x
      · exact .inr (e ▸ ⟨hxV, hx⟩)
      · exact .inl (hsub ⟨hy, e⟩))
  obtain ⟨B, hB, hBs⟩ := hmem
  obtain ⟨A, hA, hxA, hAs, hAc⟩ := hl x (hf.continuousAt.preimage_mem_nhds hB)
  have him (x' : X) (h' : x' ∈ A) : l x' ∈ U ∪ (V ∩ W) :=
    hBs (by rw [mem_preimage, hlp]; exact hAs h')
  filter_upwards [hA.mem_nhds hxA] with z hz
  rcases him z hz with hzU | hzW
  swap
  · exact hzW.2
  exfalso
  -- If l visits both, then g visits both as well in contradiction
  -- to connectedness.
  let T : Set S := (↑) ⁻¹' A
  have ht : IsPreconnected T :=
    IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp (by
      rw [show (↑) '' T = A ∩ S by rw [image_preimage_eq_inter_range, Subtype.range_val]]
      exact hAc.2)
  have meet (D : Set Y) (hD : IsOpen D) (w : X) (hwA : w ∈ A) (hwD : l w ∈ D) :
      (g '' T ∩ D).Nonempty := by
    have hFw : ∀ᶠ t in F w, t ∈ T := preimage_mem_comap (hA.mem_nhds hwA)
    obtain ⟨t, htD, htT⟩ :=
      (((hc w).frequently (hD.eventually_mem hwD)).and_eventually hFw).exists
    exact ⟨_, ⟨_, htT, rfl⟩, htD⟩
  have hgt : g '' T ⊆ U ∪ V := by
    rintro _ ⟨t, htT, rfl⟩
    rw [← he]
    exact (him _ htT).imp_right And.left
  obtain ⟨_, -, h1, h2⟩ := ht.image g hg.continuousOn U V hU hV hgt
    (meet _ hU z hz hzU) (meet _ hV x hxA hxV)
  exact disjoint_left.mp hdis h1 h2

end

namespace HolLarge

variable [CManifold M]

public theorem extend_continuous (h : HolLarge S)
    {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {p : Y → Z} (hp : IsProperMap p) (hfin : ∀ z, (p ⁻¹' {z}).Finite)
    {f : M → Z} (hf : Continuous f) {g : S → Y} (hg : Continuous g)
    (hw : ∀ x, p (g x) = f x) :
    ∃ l : M → Y, Continuous l ∧ (∀ x, p (l x) = f x) ∧ ∀ x : S, l x = g x :=
  extends_lift_finite_proper h.dense h.locally_connected hp hfin hf hg hw

public theorem connected [ConnectedSpace M] (h : HolLarge S) :
    IsConnected S := by
  classical
  refine ⟨h.dense.nonempty, isPreconnected_iff_preconnectedSpace.mpr
    (preconnectedSpace_iff_clopen.mpr (fun A hA => ?_))⟩
  rcases A.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact .inl h0
  right
  have hg := (continuous_boolIndicator_iff_isClopen A).mpr hA
  obtain ⟨l, hl, -, he⟩ := h.extend_continuous (isProperMap_const ())
    (fun _ => toFinite _) continuous_const hg (fun _ => rfl)
  apply eq_univ_of_forall
  intro y
  have e : l y = l x := (isPreconnected_range hl).subsingleton (mem_range_self _) (mem_range_self _)
  simpa [he, boolIndicator, hx] using e

/-! ### Removability

In a chart, test holomorphicity on lines. For lines based in the large set
the Cauchy formula with a countable exceptional set suffices. The remaining
lines then follow by taking limits.
-/

omit [CManifold M] in
private theorem along (h : HolLarge S) {r : ℝ} (hr : 0 < r)
    {f : M → ℂ} {g : ℂ → M} (hg0 : g 0 ∈ S)
    (hg : ∀ z ∈ closedBall 0 r,
      HolAt g z ∧ ContinuousAt f (g z) ∧ (g z ∈ S → HolAt f (g z))) :
    ∀ z ∈ ball 0 r, DifferentiableAt ℂ (f ∘ g) z := by
  have hp := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (f := f ∘ g) (R := ⟨r, hr.le⟩)
    (h.curve hr (fun z hz => (hg z (ball_subset_closedBall hz)).1) hg0)
    (fun z hz => ((hg z hz).2.1.comp (hg z hz).1.continuousAt).continuousWithinAt)
    (by
      rintro z ⟨hz, hz'⟩
      obtain ⟨h1, -, h2⟩ := hg z (ball_subset_closedBall hz)
      have : g z ∈ S := by_contra fun hn => hz' ⟨hz, hn⟩
      exact ((h2 this).comp h1).analyticAt.differentiableAt)
    (by exact hr)
  intro z hz
  have hn : ‖z‖ < r := by simpa only [mem_ball, dist_zero_right] using hz
  exact (hp.analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_coe_iff (b := ⟨r, hr.le⟩) (norm_nonneg z)).mpr hn)).differentiableAt

public theorem holAt (h : HolLarge S) {x : M} {f : M → ℂ}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ (y ∈ S → HolAt f y)) :
    HolAt f x := by
  obtain ⟨n, e, hx⟩ := CManifold.exists_dim x
  have ht := e.map_source hx
  rw [← e.left_inv hx, ← e.symm.regAt_comp_iff le_rfl ht, holAt_iff]
  apply analyticAt_of_lines
  rw [← e.left_inv hx] at hf
  filter_upwards [eventually_eventually_nhds.mpr
    ((e.open_target.eventually_mem ht).and ((e.symm.continuousAt ht).eventually hf))]
    with y hy
  obtain ⟨hyt, hyc, -⟩ := hy.self_of_nhds
  refine ⟨hyc.comp (e.symm.continuousAt hyt), fun v => ?_⟩
  -- Prove line differentiability in direction v based at y by letting
  -- bases in e '' S tend to y. Apply analyticAt_of_joint, since on a fixed
  -- closed disc the restrictions are holomorphic by 'along'.
  let l := map e (𝓝[S] (e.symm y))
  have : (𝓝[S] (e.symm y)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (h.dense _)
  have hl : l ≤ 𝓝 y := by
    rw [← e.right_inv hyt]
    exact (e.continuousAt (e.map_target hyt)).continuousWithinAt
  have hls : ∀ᶠ w in l, e.symm w ∈ S :=
    eventually_map.mpr (by
      filter_upwards [eventually_mem_nhdsWithin,
        (e.eventually_left_inv (e.map_target hyt)).filter_mono nhdsWithin_le_nhds]
      intro z hz he; rwa [he])
  let L (w : Cn n) (z : ℂ) := w + z • v
  have hj (z) : Tendsto (Function.uncurry L) (𝓝 y ×ˢ 𝓝 z) (𝓝 (L y z)) :=
    tendsto_fst.add (tendsto_snd.smul tendsto_const_nhds)
  have hj0 := hj 0
  rw [show L y 0 = y by simp [L]] at hj0
  obtain ⟨A, hA, B, hB, hs⟩ := mem_prod_iff.mp (hj0.eventually hy)
  refine (analyticAt_of_joint (g := fun w => f ∘ e.symm ∘ L w) (l := l) ?_ ?_).differentiableAt
  · obtain ⟨r, hr, hrB⟩ := nhds_basis_closedBall.mem_iff.mp hB
    filter_upwards [prod_mem_prod ((show ∀ᶠ w in l, w ∈ A from hl hA).and hls)
      (ball_mem_nhds _ hr)]
    rintro ⟨w, z⟩ ⟨⟨hw, hwS⟩, hz⟩
    refine h.along hr (by simpa [L]) ?_ z hz
    intro t ht'
    obtain ⟨ht1, ht2⟩ := hs (a := (w, t)) ⟨hw, hrB ht'⟩
    change L w t ∈ _ at ht1
    exact ⟨(e.symm_regAt ht1).comp (by unfold L; fun_prop), ht2⟩
  · filter_upwards [hB] with z hz
    obtain ⟨hz1, hz2, -⟩ := hs (a := (y, z)) ⟨mem_of_mem_nhds hA, hz⟩
    exact (hz2.comp (e.symm.continuousAt hz1)).tendsto.comp
      ((hj z).mono_left (prod_mono hl le_rfl))

/-- For a continuous map into the complex points of a scheme, holomorphic
on a large set implies holomorphic. -/
public theorem holAt_pt (h : HolLarge S) {x : M} {Y : Scheme.{0}} {f : M → Y.pt ℂ}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ (y ∈ S → HolAt f y)) : HolAt f x := by
  rw [Scheme.pt.regAt_iff]
  filter_upwards [eventually_eventually_nhds.mpr hf] with y hy
  have hc := Scheme.pt.continuous_support.continuousAt.comp hy.self_of_nhds.1
  refine ⟨hc, fun a ha => h.holAt ?_⟩
  filter_upwards [hy, hc.eventually ha.eventually] with z hz haz
  have he := haz.holAt_eval (x := f z)
  exact ⟨he.continuousAt.comp hz.1, fun hS => he.comp (hz.2 hS)⟩

public theorem extend_finite (h : HolLarge S) (ho : IsOpen S)
    {B : Scheme.{0}} {X Y : SFT B} {s : B.pt ℂ}
    (p : Y ⟶ X) [IsFinite p.hom]
    {f : M → X.pt s} (hf : Continuous f)
    {g : S → Y.pt s} (hg : ∀ x, HolAt g x)
    (hw : ∀ x, p.pt (g x) = f x) :
    ∃ l : M → Y.pt s, (∀ x, HolAt l x) ∧ (∀ x, p.pt (l x) = f x) ∧
      ∀ x : S, l x = g x := by
  obtain ⟨l, hc, hl, he⟩ := h.extend_continuous
    (p.hom.isProperMap_an p.over) (fun _ => p.finite_pointsFiber _)
    hf (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt) hw
  refine ⟨l, fun x => regAt_subtype.mpr (h.holAt_pt (.of_forall fun y =>
    ⟨(continuous_subtype_val.comp hc).continuousAt, fun hy => regAt_subtype.mp ?_⟩)), hl, he⟩
  rw [← regAt_restrict (f := l) (x := ⟨y, hy⟩) (ho.mem_nhds hy),
      show S.domRestrict l = g from funext he]
  exact hg _

end HolLarge

/-! ### Generic supports

If z is generic for the image and Zariski neighborhoods of z pull back
to dense sets, then for holomorphic maps with Baire
source, the set mapping to z is large and a Gδ. Here we assume
that z has a countable neighborhood basis, as holds locally finite type
over a countable ring.
-/

section

variable {k : Type} [CommRing k] [Countable k]

public theorem _root_.AlgebraicGeometry.Sp.countable_ring
    {R : Type} [CommRing R] (f : Sp R ⟶ Sp k) [LocallyOfFiniteType f] :
    Countable R := by
  let p := Spec.preimage f
  let : Algebra k R := p.hom.toAlgebra
  have h : Algebra.FiniteType k R := HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType) (φ := p) |>.mp (by
      simpa [p] using (inferInstance : LocallyOfFiniteType f))
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  have : Countable (MvPolynomial (Fin n) k) := AddMonoidAlgebra.coeffEquiv.injective.countable
  exact hg.countable

private theorem second_spec {R : Type} [CommRing R] (f : Sp R ⟶ Sp k)
    [LocallyOfFiniteType f] : SecondCountableTopology (Sp R) :=
  have := Sp.countable_ring f
  PrimeSpectrum.isTopologicalBasis_basic_opens.secondCountableTopology (countable_range _)

public theorem _root_.AlgebraicGeometry.Scheme.Hom.firstCountableTopology
    {X : Scheme.{0}} (f : X ⟶ Sp k) [LocallyOfFiniteType f] :
    FirstCountableTopology X := by
  constructor
  intro x
  obtain ⟨y, hy⟩ := X.affineCover.covers x
  let i := X.affineCover.idx x
  have : SecondCountableTopology (X.affineCover.X i) :=
    @second_spec _ _ _ _ _ (X.affineCover.f i ≫ f)
      (inferInstanceAs (LocallyOfFiniteType (X.affineCover.f i ≫ f)))
  rw [← hy, ← (X.affineCover.f i).isOpenEmbedding.map_nhds_eq]
  infer_instance

end

public theorem generic_support_large {X : Scheme.{0}} [FirstCountableTopology X]
    [BaireSpace M] {f : M → X.pt ℂ} (hf : ∀ x, HolAt f x)
    {z : X} (hz : ∀ x, (f x).support ≤ z)
    (hd : ∀ U, IsOpen U → z ∈ U → Dense {x | (f x).support ∈ U}) :
    HolLarge {x | (f x).support = z} ∧ IsGδ {x | (f x).support = z} := by
  obtain ⟨U, hU, hb⟩ := (nhds_basis_opens z).exists_antitone_subbasis
  have ho (n) : IsOpen {x | (f x).support ∈ U n} :=
    (hU n).2.preimage (Scheme.pt.continuous_support.comp
      (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt))
  have hd' (n) := hd (U n) (hU n).2 (hU n).1
  have e : {x | (f x).support = z} = ⋂ n, {x | (f x).support ∈ U n} := by
    ext x
    simp only [mem_ofPred, mem_iInter]
    refine ⟨fun h n => h.symm ▸ (hU n).1, fun h =>
      (Specializes.antisymm ?_ (Scheme.le_iff_specializes.mp (hz x))).eq⟩
    rw [specializes_iff_mem_closure, _root_.mem_closure_iff]
    intro V hV hzV
    obtain ⟨n, hn⟩ := hb.mem_iff.mp (hV.mem_nhds hzV)
    exact ⟨_, hn (h n), rfl⟩
  rw [e]
  exact ⟨.iInter (fun n => .scheme_preimage hf (hU n).2 (hd' n))
    (dense_iInter_of_isOpen ho hd'), .iInter (fun n => (ho n).isGδ)⟩

public theorem exists_generic_support {X : Scheme.{0}} [CManifold M] [ConnectedSpace M]
    {f : M → X.pt ℂ} (hf : ∀ x, HolAt f x) :
    ∃ z : X, (∀ x, (f x).support ≤ z) ∧
      ∀ U, IsOpen U → z ∈ U → Dense {x | (f x).support ∈ U} := by
  have hz := (Scheme.pt.isIrreducible_hol_range hf).closure.isGenericPoint_genericPoint
    isClosed_closure
  refine ⟨_, fun x => Scheme.le_iff_specializes.mpr
    (hz.specializes (subset_closure ⟨x, rfl⟩)), fun U hU hzu => ?_⟩
  obtain ⟨_, hu, x, rfl⟩ := _root_.mem_closure_iff.mp hz.mem U hU hzu
  exact Scheme.pt.dense_hol_preimage hf hU ⟨x, hu⟩

end OAI.NumberTheory.Transcendence.Analytic
