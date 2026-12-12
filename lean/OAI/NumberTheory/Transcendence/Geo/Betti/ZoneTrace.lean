module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneCosheaf
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneCompare
public import OAI.NumberTheory.Transcendence.Geo.Betti.DiagonalClass
import OAI.NumberTheory.Transcendence.Geo.Betti.NormalTransport

/-!
# Top trace from local purity

Apply MV induction, starting with compact convex (in coordinates)
support sets. Transport of point classes along paths uses the
oriented graph class.
-/

@[expose] public section
noncomputable section

open Function Set Topology
open scoped ContinuousMap unitInterval

namespace OAI.NumberTheory.Transcendence.Betti

/-! ## Convex supports -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (R : Type) [CommRing R]

namespace Dilation

variable {K : Set E} {x : E}

lemma escape (h : StarConvex ℝ x K) {y : E} (hy : y ∈ Kᶜ) {t : ℝ} (ht : 1 ≤ t) :
    x + t • (y-x) ∈ Kᶜ := by
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  intro m; apply hy
  simpa [smul_smul, ht'.ne'] using
    h.add_smul_mem m (inv_nonneg.mpr ht'.le) (inv_le_one_of_one_le₀ ht)

lemma bijective (hc : IsCompact K) (cv : Convex ℝ K) (hx : x ∈ K) (i : ℤ) :
    Bijective (subForget R (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) i) := by
  let P : Set E := {x}ᶜ
  obtain ⟨r,hr⟩ := hc.isBounded.subset_ball x
  have pos := Metric.pos_of_mem_ball (hr hx)
  have dpos (y : P) : 0 < ‖y.val-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr y.property)
  let F : C(I × P, E) := ⟨fun z => x + (1 + z.1.val * r / ‖z.2.val-x‖) • (z.2.val-x),by
    fun_prop (disch := intro; exact (dpos _).ne')⟩
  have one (t : I) (y : P) : 1 ≤ 1 + t.val * r / ‖y.val-x‖ :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg t.property.1 pos.le) (norm_nonneg _))
  have start (y : P) : F (0,y) = y := by simp [F]
  have last (y : P) : F (1,y) ∈ Kᶜ := by
    intro m; replace m := hr m
    rw [Metric.mem_ball,dist_eq_norm] at m
    simp only [F,ContinuousMap.coe_mk,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (one 1 y))] at m
    rw [add_mul,div_mul_cancel₀ _ (dpos y).ne'] at m
    simp at m; exact (dpos y).not_gt m
  let f := subIncl (compl_subset_compl.mpr (singleton_subset_iff.mpr hx))
  let g : C(P, ↥(Kᶜ)) := ⟨fun y => ⟨_,last y⟩, by fun_prop⟩
  refine subForget_bijective R _ ⟨f,g,?_,?_⟩ rfl i
  · exact .symm ⟨{
      toFun := fun z => ⟨F (z.1,f z.2),escape (cv.starConvex hx) z.2.property (one _ (f z.2))⟩
      map_zero_left := fun y => Subtype.ext (start (f y))
      map_one_left := fun _ => rfl }⟩
  · exact .symm ⟨{
      toFun := fun z => ⟨F z,escape ((convex_singleton x).starConvex rfl) z.2.property (one _ z.2)⟩
      map_zero_left := fun y => Subtype.ext (start y)
      map_one_left := fun _ => rfl }⟩

lemma square_iff {A B C D : Type} {t : A → B} {l : A → C} {r : B → D} {b : C → D}
    (hl : Bijective l) (hr : Bijective r) (sq : ∀ x, r (t x) = b (l x)) :
    Bijective t ↔ Bijective b := by
  rw [← hr.of_comp_iff',show r ∘ t = b ∘ l from funext sq,Bijective.of_comp_iff _ hl]

lemma near_iff [T1Space Y] {S : Set X} {T : Set Y}
    (f : C(X, Y)) (hf : IsOpenEmbedding f) (image : f '' S = T) (hc : IsClosed T)
    {x : X} (hx : x ∈ S) (i : ℤ) :
    Bijective (subForget R (compl_subset_compl.mpr (singleton_subset_iff.mpr
      (image.le (mem_image_of_mem f hx)))) i) ↔
    Bijective (subForget R (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) i) := by
  subst T
  have n : NearSupp (f '' S)ᶜ f :=
    ⟨hc.isOpen_compl,hf,by rw [compl_compl]; exact image_subset_range ..⟩
  have m : NearSupp {f x}ᶜ f :=
    ⟨isClosed_singleton.isOpen_compl,hf,by rw [compl_compl,singleton_subset_iff]; exact mem_range_self x⟩
  refine square_iff (m.bijective_of_eq R
      (Set.ext fun _ => not_congr hf.injective.eq_iff : _ = {x}ᶜ) i)
    (n.bijective_of_eq R (by rw [preimage_compl,preimage_image_eq _ hf.injective]) i) (fun a => ?_)
  rw [subPull_subForget,subForget_subPull]

lemma chart [T2Space X] (e : OpenPartialHomeomorph X E) {S : Set X}
    (hs : S ⊆ e.source) (hc : IsCompact S) (cv : Convex ℝ (e '' S))
    {x : X} (hx : x ∈ S) (i : ℤ) :
    Bijective (subForget R (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) i) := by
  let f := subVal e.source
  let g : C(e.source, E) := ⟨_,continuous_subtype_val.comp e.toHomeomorphSourceTarget.continuous⟩
  have hi : f '' (f ⁻¹' S) = S := image_preimage_eq_of_subset
    (hs.trans (by rw [show range f = e.source from Subtype.range_val]))
  have gi : g '' (f ⁻¹' S) = e '' S := (image_image e f _).symm.trans (congrArg _ hi)
  have hg : IsOpenEmbedding g :=
    e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding
  have hx' : (⟨x,hs hx⟩ : e.source) ∈ f ⁻¹' S := hx
  have c := hc.image_of_continuousOn (e.continuousOn.mono hs)
  exact (near_iff R f e.open_source.isOpenEmbedding_subtypeVal hi hc.isClosed hx' i).mpr
    ((near_iff R g hg gi c.isClosed hx' i).mp
      (bijective R c cv (mem_image_of_mem e hx) i))

end Dilation

open Zone Supp Analytic

namespace CompactPair

variable {D U : Type} [TopologicalSpace D] [TopologicalSpace U] [Plots U]
  {b : C(D, X)} {j : C(U, X)} {d : ℕ}
  (p : CompactPair b j d)

lemma _root_.OAI.NumberTheory.Transcendence.Betti.Zone.Supp.bij_read {S : Set X} (h : IsClosed S) (i : ℤ) :
    Bijective (readSub : L R S i →ₗ[R] subH R Sᶜ i) :=
  bijective_readSub (.sub_open h.isOpen_compl) i

include p

lemma closed_pt (x : U) : IsClosed ({j x} : Set X) :=
  have := p.regular.t2
  isClosed_singleton

def seeds (p : CompactPair b j d) : Seeds R j (2*d) where
  point x := ((bij_read R (p.closed_pt x) _).2 (p.localPoint R x)).choose

lemma readPoint (x : U) :
    readSub ((p.seeds R).point x) = p.localPoint R x :=
  ((bij_read R (p.closed_pt x) _).2 (p.localPoint R x)).choose_spec

variable {S : Set X}

lemma readGen (x : U) (hx : j x ∈ S) :
    readSub ((p.seeds R).gen x hx) =
      subForget R (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) _ (p.localPoint R x) := by
  rw [← p.readPoint R,subForget_readSub]
  rfl

variable [Purity]

omit p [Purity] [Plots U] in
lemma slice_maps (x : U) (hx : j x ∈ S) :
    MapsTo ((ContinuousMap.const X x).prodMk (.id X)) Sᶜ (graphSet j)ᶜ :=
  fun y hy (e : j x = y) => hy (e ▸ hx)

lemma graph_slice (x : U) :
    subPull R _ (slice_maps x (mem_singleton (j x))) _ (p.graphClass R) =
      p.localPoint R x := by
  apply p.localPoint_unique
  rw [subPull_comp_apply]
  have t := Transverse.to_diagonal (p.dim x)
  refine (subPull_comp_apply R _ t.compl _ p.graph_mapsTo _).symm.trans ?_
  rw [p.subPull_graphClass R,(p.pure_singleton x).subPull_theta R p.pure_diagonal t]

lemma readGen_graph (x : U) (hx : j x ∈ S) :
    readSub ((p.seeds R).gen x hx) =
      subPull R _ (slice_maps x hx) _ (p.graphClass R) := by
  rw [p.readGen R,← p.graph_slice R,subForget_subPull]

lemma gen_joined {x y : U} (hx : j x ∈ S) (hy : j y ∈ S) (h : JoinedIn (j ⁻¹' S) x y) :
    (p.seeds R).gen x hx = (p.seeds R).gen y hy := by
  obtain ⟨γ,hγ⟩ := h
  let K := range (j ∘ γ)
  have sub : K ⊆ S := range_subset_iff.mpr hγ
  have hx' : j x ∈ K := ⟨0,congrArg _ γ.source⟩
  have hy' : j y ∈ K := ⟨1,congrArg _ γ.target⟩
  have := p.regular.t2
  have c : IsClosed K := (isCompact_range (j.continuous.comp γ.continuous)).isClosed
  rw [← Seeds.send_gen _ _ hx' sub,← Seeds.send_gen _ _ hy' sub]
  refine congrArg _ ((bij_read R c _).1 ?_)
  rw [readGen_graph,readGen_graph]
  have := NormalTransport.intervalContractible
  refine subPull_family (γ.toContinuousMap.prodMap (.id X)) 0 1 _ _
    ?_ ?_ ?_ (slice_maps x hx') (slice_maps y hy') _
  · exact fun _ => Prod.ext γ.source rfl
  · exact fun _ => Prod.ext γ.target rfl
  exact fun z hz e => hz ⟨z.1,e⟩

lemma good_connected (x : U) (hx : j x ∈ S) (conn : IsPathConnected (j ⁻¹' S))
    (hc : IsClosed S) (bij : ∀ i, Bijective
      (subForget R (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) i)) :
    (p.seeds R).Good S := by
  let a i := LinearEquiv.ofBijective _ (bij_read R hc i)
  let b i := LinearEquiv.ofBijective _ (bij i)
  let c i := LinearEquiv.ofBijective _ ((p.near_point x).bijective_of_eq R (p.preimage_point x) i)
  have pure := p.pure_singleton x
  let t {k i : ℤ} (h : k+2*d=i) := LinearEquiv.ofBijective _ (pure.thom_bijective R h)
  let u {k i : ℤ} (h : k+2*d=i) : L R S i ≃ₗ[R] cohom R (↥({x} : Set U)) k :=
    (a i).trans ((b i).symm.trans ((c i).trans (t h).symm))
  let f : R →ₗ[R] cohom R (↥({x} : Set U)) 0 := {
    constClass _ with map_smul' := fun _ _ => constClass_smul .. }
  let e := LinearEquiv.ofBijective f constClass_bijective
  let g := (u (zero_add _)).trans e.symm
  have hg : g ((p.seeds R).gen x hx) = 1 := by
    have h₁ : a _ ((p.seeds R).gen x hx) = b _ (p.localPoint R x) := p.readGen ..
    have h₂ : c _ (p.localPoint R x) = t (zero_add _) (e 1) :=
      (p.subPull_localPoint R x).trans pure.thom_one.symm
    dsimp only [g,u,LinearEquiv.trans_apply]
    rw [h₁,LinearEquiv.symm_apply_apply,h₂,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  constructor
  · intro i hi
    have : Subsingleton (cohom R (↥({x} : Set U)) (i-2*d)) :=
      cohom_subsingleton_contractible (by omega)
    exact (u (sub_add_cancel i _)).injective.subsingleton
  · intro M h z
    have hz : g z • (p.seeds R).gen x hx = z := g.injective (by simp [hg])
    rw [← hz]; exact M.smul_mem _ (h x hx)
  · refine ⟨g.toLinearMap,fun y hy => ?_⟩
    rw [p.gen_joined R hy hx (conn.joinedIn y hy x hx)]
    exact hg

lemma good_convex (e : OpenPartialHomeomorph X E) (sub : S ⊆ range j)
    (hs : S ⊆ e.source) (hc : IsCompact S) (cv : Convex ℝ (e '' S)) :
    (p.seeds R).Good S := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact .empty
  have conn : IsPathConnected S := by
    have inv : LeftInvOn e.symm e S := fun _ hz => e.left_inv (hs hz)
    have im : e '' S ⊆ e.target := image_subset_iff.mpr fun _ hz => e.map_source (hs hz)
    rw [← inv.image_image]
    exact (cv.isPathConnected (ne.image e)).image' (e.symm.continuousOn.mono im)
  obtain ⟨y,hy⟩ := ne
  obtain ⟨x,rfl⟩ := sub hy
  have := p.regular.t2
  refine p.good_connected R x hy ?_ hc.isClosed (Dilation.chart R e hs hc cv hy)
  rwa [p.openEmbedding.isInducing.isPathConnected_iff,image_preimage_eq_of_subset sub]

lemma good_chart [ProperSpace E] (e : OpenPartialHomeomorph X E)
    (sub : S ⊆ range j) (hs : S ⊆ e.source) (op : IsOpen S) :
    (p.seeds R).Good S := by
  have := p.compact
  have := p.regular.metrizable
  refine Seeds.Good.cover (fun K => K ⊆ S ∧ IsCompact K ∧ Convex ℝ (e '' K))
    (fun h => h.1) (Or.inr fun _ h => h.2.1.isClosed) ?_ ?_
    (fun _ h => p.good_convex R e (h.1.trans sub) (h.1.trans hs) h.2.1 h.2.2)
  · rintro K L ⟨h,c,v⟩ ⟨h',c',v'⟩
    rw [e.injOn.image_inter (h.trans hs) (h'.trans hs)]
    exact ⟨inter_subset_left.trans h,c.inter c',v.inter v'⟩
  · intro x hx
    obtain ⟨r,pos,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (e.image_mem_nhds (hs hx) (op.mem_nhds hx))
    have ht := h.trans (image_subset_iff.mpr fun _ hz => e.map_source (hs hz))
    have l : LeftInvOn e.symm e S := fun _ hz => e.left_inv (hs hz)
    have l' := (show LeftInvOn e e.symm e.target from fun _ => e.right_inv).mono ht
    refine ⟨_, ⟨(image_mono h).trans l.image_image.le,
      (isCompact_closedBall ..).image_of_continuousOn (e.symm.continuousOn.mono ht),?_⟩,?_⟩
    · rw [l'.image_image]; exact convex_closedBall ..
    · replace l := l hx
      simpa [l] using mem_interior_iff_mem_nhds.mpr
        (e.symm.image_mem_nhds (e.map_source (hs hx)) (Metric.closedBall_mem_nhds _ pos))

lemma good : (p.seeds R).Good (range j) := by
  have := p.compact
  have := p.regular.metrizable
  apply Seeds.Good.of_local p.openEmbedding.isOpen_range
  rintro _ ⟨x,rfl⟩
  have : Nonempty U := ⟨x⟩
  let k := p.openEmbedding.toOpenPartialHomeomorph j
  obtain ⟨c,hx⟩ := p.dim x
  let e := k.symm.trans c.toOpenPartialHomeomorph
  have sub : e.source ⊆ range j := by
    rw [show e.source = _ from k.symm.trans_source _]
    exact fun _ h => ⟨_,k.right_inv h.1⟩
  refine ⟨e.source,?_,fun _ op h => p.good_chart R e (h.trans sub) h op⟩
  rw [e.open_source.interior_eq,show e.source = _ from k.symm.trans_source _]
  refine ⟨k.map_source (show x ∈ _ from trivial),?_⟩
  change k.symm (k x) ∈ c.source
  rwa [k.left_inv trivial]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem hasTopTrace : HasTopTrace R p := by
  have model : Models b (range j)ᶜ :=
    .of_reg _ p.embedding p.range_eq p.regular p.regular_bd
  let e i : L R (range j) i ≃ₗ[R] relCohom R b i :=
    LinearEquiv.ofBijective _ (readRel_bijective (r := supp (range j)) b (.id _) model i)
  have pt (x : U) : e _ ((p.seeds R).gen x (mem_range_self x)) = p.point R x := by
    rw [point,← p.readPoint R,fromSub,readSub,relPullH_readRel]
    exact readRel_relax _ (supp_mono (singleton_subset_iff.mpr (mem_range_self x)))
      _ (fun _ => trivial) model.mem _
  have h := p.good R
  constructor
  · refine eq_top_iff.mpr (fun a _ => ?_)
    obtain ⟨u,rfl⟩ := (e _).surjective a
    refine h.span ((Submodule.span R (range (p.point R))).comap (e _).toLinearMap) ?_ u
    exact fun x _ => Submodule.subset_span ⟨x,(pt x).symm⟩
  · rintro x y ⟨γ⟩
    rw [← pt,← pt,p.gen_joined R (mem_range_self x) (mem_range_self y)
      ⟨γ,fun _ => mem_range_self _⟩]
  · refine ⟨h.trace ∘ₗ (e _).symm.toLinearMap,(p.isTrace_iff _).mpr (fun x => ?_)⟩
    rw [← pt,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,h.trace_gen]
  · intro i hi
    have := h.high hi
    exact (e i).surjective.subsingleton

end CompactPair

theorem TracePurity.assemblyStep [Purity] : TracePurity where
  has_top_trace R _ _ _ _ _ _ _ _ _ _ _ p := p.hasTopTrace R

end OAI.NumberTheory.Transcendence.Betti
