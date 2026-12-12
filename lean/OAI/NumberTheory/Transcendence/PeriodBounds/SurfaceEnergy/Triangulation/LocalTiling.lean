module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.WeakTiling
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Cuts

/-!
# Local tilings of a cut domain

*Arithmetic estimates* §C7 (6518), smooth triangulation.
In coordinates at a frontier point, choose a projection transverse to
the outgoing walls and solve separately to right and left.
The positive sector angle hypothesis lets us apply `Screen.tileable`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

variable {S : Type} [TopologicalSpace S]

namespace Coordinates
variable (c : Coordinates S) {a x : S}

def write (a : S) (z : ℂ) : S :=
  letI : Nonempty S := ⟨a⟩
  Function.invFunOn (c.read a) (c.src a) z

lemma continuous (a) : ContinuousOn (c.read a) (c.src a) :=
  continuousOn_iff_continuous_domRestrict.mpr (c.embedding a).continuous

lemma continuousAt (hx : x ∈ c.src a) : ContinuousAt (c.read a) x :=
  (c.continuous a).continuousAt ((c.source a).mem_nhds hx)

lemma inj (a) : InjOn (c.read a) (c.src a) :=
  injOn_iff_injective.mpr (c.embedding a).injective

lemma write_read (hx : x ∈ c.src a) : c.write a (c.read a x) = x :=
  letI : Nonempty S := ⟨a⟩
  (c.inj a).leftInvOn_invFunOn hx

lemma decode {z : ℂ} {U} (hz : z ∈ c.view a U) :
    c.write a z ∈ c.src a ∧ c.write a z ∈ U ∧ c.read a (c.write a z) = z := by
  obtain ⟨y,⟨hy, hu⟩,rfl⟩ := hz
  rw [c.write_read hy]
  exact ⟨hy, hu, rfl⟩

lemma map (hx : x ∈ c.src a) (U : Set S) :
    (𝓝[U] x).map (c.read a) = 𝓝[c.view a U] (c.read a x) := by
  have h : Subtype.val '' (Subtype.val ⁻¹' U : Set (c.src a)) = c.src a ∩ U := by
    rw [image_preimage_eq_inter_range, Subtype.range_val, inter_comm]
  have hl := IsEmbedding.subtypeVal.map_nhdsWithin_eq (Subtype.val ⁻¹' U) (⟨x,hx⟩ : c.src a)
  rw [h, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds ((c.source a).mem_nhds hx))] at hl
  show (𝓝[U] (⟨x,hx⟩ : c.src a).val).map _ = _
  rw [← hl, map_map, view, ← h, image_image]
  exact (c.embedding a).map_nhdsWithin_eq _ _

lemma continuous_write (a : S) (U : Set S) : ContinuousOn (c.write a) (c.view a U) := by
  rintro _ ⟨x,⟨hx,_⟩,rfl⟩
  rw [ContinuousWithinAt, ← c.map hx, c.write_read hx, tendsto_map'_iff]
  exact (tendsto_id'.mpr nhdsWithin_le_nhds).congr'
    (by filter_upwards [mem_nhdsWithin_of_mem_nhds ((c.source a).mem_nhds hx)]
        with y hy using (c.write_read hy).symm)

lemma mono (a : S) {U V : Set S} (h : U ⊆ V) : c.view a U ⊆ c.view a V :=
  image_mono (inter_subset_inter_right _ h)

end Coordinates

variable {c : Coordinates S} {U : Set S} {a x : S}

lemma right_of_pos {a d : ℝ} {f : ℝ → ℝ} (h : HasDerivWithinAt f d (Ici a) a)
    (hd : 0 < d) : ∀ᶠ t in 𝓝[>] a, f a < f t := by
  have hs : Tendsto (slope f a) (𝓝[>] a) (𝓝 d) := by
    simpa using hasDerivWithinAt_iff_tendsto_slope.mp h
  filter_upwards [self_mem_nhdsWithin, (hs.eventually (lt_mem_nhds hd))] with t ht hp
  rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr ht)] at hp
  exact sub_pos.mp hp

lemma stripe_closure {V : Set ℂ} (op : IsOpen V) {l u : ℝ} (lt : l < u)
    {z : ℂ} (hz : z ∈ V) (i : z.re ∈ Icc l u) : z ∈ closure (stripe l u V) := by
  refine op.closure_inter ⟨?_, hz⟩
  rwa [← Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re,
    closure_Ioo lt.ne]

lemma Sturdy.cle (M : ℂ ≃L[ℝ] ℂ) {K : Set ℂ} : Sturdy K M :=
  Sturdy.total M.symm M.contDiff M.symm.contDiff M.symm_apply_apply

lemma Cutting.decode_closure [T2Space S] (h : Cutting c U) (hx : x ∈ c.src a) :
    c.view a (closure U) ∈ 𝓝[closure (c.view a U)] (c.read a x) := by
  obtain ⟨A,B,ha,hb,hs,hx',hd⟩ :=
    (h.compact.inter_right (c.source a).isClosed_compl).separation_of_notMem
      (x := x) (fun e => e.2 hx)
  let K := closure U ∩ Aᶜ
  have hk : K ⊆ c.src a := fun y hy => of_not_not fun e => hy.2 (hs ⟨hy.1,e⟩)
  have hc : IsClosed (c.read a '' K) :=
    ((h.compact.inter_right ha.isClosed_compl).image_of_continuousOn
      ((c.continuous a).mono hk)).isClosed
  have hm : c.read a '' K ∈ 𝓝[c.view a U] (c.read a x) := by
    rw [← c.map hx, mem_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hb.mem_nhds hx'), self_mem_nhdsWithin]
      with y hy hy'
    exact ⟨y, ⟨subset_closure hy', disjoint_right.mp hd hy⟩, rfl⟩
  obtain ⟨D,o,d,p⟩ := mem_nhdsWithin.mp hm
  exact mem_nhdsWithin.mpr ⟨D, o, d,
    o.inter_closure.trans ((closure_minimal p hc).trans
      (image_mono fun _ hy => ⟨hk hy, hy.1⟩))⟩

/-- Frontier germs covered by arcs, in plane coordinates. -/
structure FrontierArcs (V : Set ℂ) (z : ℂ) (R : Set (ℝ → ℂ)) : Prop where
  finite : R.Finite
  base {r} : r ∈ R → r 0 = z
  smooth {r} : r ∈ R → ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ r t
  regular {r} : r ∈ R → deriv r 0 ≠ 0
  cut {r} : r ∈ R → ∀ᶠ t in 𝓝[>] 0, r t ∉ V
  cover (ε : ℝ) : 0 < ε → ∀ᶠ w in 𝓝[frontier V] z, ∃ r ∈ R, w ∈ r '' Icc 0 ε
  angle {r s} (hr : r ∈ R) (hs : s ∈ R) (hne : r ≠ s)
    (tan : SameRay ℝ (deriv r 0) (deriv s 0))
    (L : ℂ →L[ℝ] ℝ) (transverse : ∀ r ∈ R, L (deriv r 0) ≠ 0) :
    ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝[>] (0:ℝ), L (r p.1) = L (s p.2) →
      r p.1 ≠ s p.2 ∧ ¬ openSegment ℝ (r p.1) (s p.2) ⊆ V

lemma Walls.starry [T2Space S] (h : Cutting c U) {R} (w : Walls c U x R) :
    FrontierArcs (c.view x U) (c.read x x) R := by
  have hm : c.view x (frontier U) ∈ 𝓝[frontier (c.view x U)] (c.read x x) := by
    filter_upwards [nhdsWithin_mono _ frontier_subset_closure (h.decode_closure (c.center x)),
      self_mem_nhdsWithin]
    rintro _ ⟨y,⟨hy,yu⟩,rfl⟩ he
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    rw [h.open_U.frontier_eq]
    rw [(h.view x).frontier_eq] at he
    exact ⟨yu, fun m => he.2 ⟨y,⟨hy,m⟩,rfl⟩⟩
  refine { w with cover := fun ε hε => ?_ }
  refine Eventually.filter_mono (nhdsWithin_le_of_mem hm) ?_
  rw [← c.map (c.center x)]
  exact w.cover ε hε

lemma Cutting.starry [T2Space S] (h : Cutting c U) (hx : x ∈ closure U) :
    ∃ R, FrontierArcs (c.view x U) (c.read x x) R := by
  by_cases m : x ∈ U
  · refine ⟨∅, .mk (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ _ => ?_) (by simp)⟩
    rw [eventually_nhdsWithin_iff, (h.view x).frontier_eq]
    filter_upwards [(h.view x).mem_nhds (show c.read x x ∈ _ from ⟨x,⟨c.center x,m⟩,rfl⟩)]
      with z hz he using (he.2 hz).elim
  · obtain ⟨R,w⟩ := h.walls x (by rw [h.open_U.frontier_eq]; exact ⟨hx,m⟩)
    exact ⟨R,w.starry h⟩

namespace FrontierArcs

variable {V : Set ℂ} {z : ℂ} {R : Set (ℝ → ℂ)} {r s : ℝ → ℂ}
  {M : ℂ ≃L[ℝ] ℂ}

def Transverse (M : ℂ ≃L[ℝ] ℂ) (R : Set (ℝ → ℂ)) : Prop :=
  ∀ r ∈ R, (M (deriv r 0)).re ≠ 0

lemma transverse (h : FrontierArcs V z R) : ∃ M, Transverse M R := by
  obtain ⟨t,ht⟩ := (h.finite.image (fun r => (deriv r 0).re / (deriv r 0).im)).exists_notMem
  have hn : Complex.mk 1 t ≠ 0 :=
    fun e => one_ne_zero (congrArg Complex.re e)
  refine ⟨(ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hn)).restrictScalars ℝ,
    fun r hr e => ?_⟩
  change (deriv r 0 * Complex.mk 1 t).re = 0 at e
  rw [Complex.mul_re] at e
  change (deriv r 0).re * 1 - (deriv r 0).im * t = 0 at e
  by_cases ez : (deriv r 0).im = 0
  · exact h.regular hr (Complex.ext (show (deriv r 0).re = 0 by rw [ez] at e; linarith) ez)
  exact ht ⟨r,hr,(div_eq_iff ez).mpr (by linarith)⟩

private structure Curve (M : ℂ ≃L[ℝ] ℂ) (z : ℂ) (r : ℝ → ℂ) (f : ℝ → ℝ) : Prop where
  pos : 0 < (M (deriv r 0)).re
  base : f (M z).re = (M z).im
  smooth : ∀ᶠ x in 𝓝 (M z).re, ContDiffAt ℝ ∞ f x
  on : ∀ᶠ t in 𝓝 0, (M (r t)).im = f (M (r t)).re
  reach : ∃ u : ℝ → ℝ, Tendsto u (𝓝[>] (M z).re) (𝓝[>] 0) ∧
    ∀ᶠ x in 𝓝[>] (M z).re, M (r (u x)) = ⟨x,f x⟩

private lemma deriv_apply (w : FrontierArcs V z R) (M : ℂ ≃L[ℝ] ℂ) (hr : r ∈ R) :
    HasDerivAt (M ∘ r) (M (deriv r 0)) 0 :=
  M.hasFDerivAt.comp_hasDerivAt _ ((w.smooth hr).self_of_nhds.differentiableAt (by simp)).hasDerivAt

private lemma deriv_real (w : FrontierArcs V z R) (M : ℂ ≃L[ℝ] ℂ) (hr : r ∈ R) :
    HasDerivAt (fun t => (M (r t)).re) (M (deriv r 0)).re 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (w.deriv_apply M hr)

private lemma curve (w : FrontierArcs V z R) (hr : r ∈ R) (hp : 0 < (M (deriv r 0)).re) :
    ∃ f, Curve M z r f := by
  have hd := w.deriv_real M hr
  have h : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ (M ∘ r) t :=
    (w.smooth hr).mono fun t ht => M.contDiff.contDiffAt.comp t ht
  have h' : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ (fun t => (M (r t)).re) t :=
    h.mono fun t ht => Complex.reCLM.contDiff.contDiffAt.comp t ht
  obtain ⟨e,eqn,h0⟩ := chart_of_deriv h'.self_of_nhds (by rw [hd.deriv]; exact hp.ne')
  rw [← eqn] at hd h'
  have eq0 : e 0 = (M z).re := by rw [eqn]; simp [w.base hr]
  have he := e.map_source h0
  have ds := e.hasDerivAt_symm he hp.ne' (by rwa [e.left_inv h0])
  have ten : Tendsto e.symm (𝓝 (e 0)) (𝓝 0) := by simpa [e.left_inv h0] using ds.continuousAt.tendsto
  refine ⟨fun x => (M (r (e.symm x))).im, hp, ?_, ?_, ?_, ?_⟩
  · rw [← eq0, e.left_inv h0, w.base hr]
  · have hn := (h'.self_of_nhds.derivWithin (m := ∞) (by simp)).continuousAt.eventually_ne
        (show deriv e 0 ≠ 0 by rw [hd.deriv]; exact hp.ne')
    rw [← eq0]
    filter_upwards [ten.eventually h, ten.eventually h', ten.eventually hn, e.open_target.mem_nhds he]
      with x hx hx' d ex
    have := smooth_chart_symm e (e.map_target ex) hx' d
    rw [e.right_inv ex] at this
    exact Complex.imCLM.contDiff.contDiffAt.comp x (hx.comp x this)
  · filter_upwards [e.eventually_left_inverse h0] with t ht
    rw [eqn] at ht
    rw [ht]
  · rw [← eq0]
    refine ⟨e.symm, tendsto_nhdsWithin_iff.mpr ⟨ten.mono_left nhdsWithin_le_nhds, ?_⟩, ?_⟩
    · simpa [e.left_inv h0] using right_of_pos ds.hasDerivWithinAt (inv_pos.mpr hp)
    · filter_upwards [(e.eventually_right_inverse he).filter_mono nhdsWithin_le_nhds] with x hx
      rw [eqn] at hx
      exact Complex.ext hx rfl

variable {f g : ℝ → ℝ}

private lemma Curve.slope (hf : Curve M z r f) (w : FrontierArcs V z R) (hr : r ∈ R) :
    (M (deriv r 0)).im = deriv f (M z).re * (M (deriv r 0)).re := by
  refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ (w.deriv_apply M hr)).unique ?_
  have ds := (hf.smooth.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  rw [← w.base hr] at ds ⊢
  exact (ds.comp 0 (w.deriv_real M hr)).congr_of_eventuallyEq hf.on

private lemma Curve.angle (hf : Curve M z r f) (hg : Curve M z s g)
    (w : FrontierArcs V z R) (hr : r ∈ R) (hs : s ∈ R) (m : Transverse M R) (hne : r ≠ s)
    (d : deriv f (M z).re = deriv g (M z).re) :
    ∀ᶠ x in 𝓝[>] (M z).re, f x ≤ g x → ∃ y ∈ Ioo (f x) (g x), Complex.mk x y ∉ M '' V := by
  have tan : SameRay ℝ (deriv r 0) (deriv s 0) := by
    refine .inr (.inr ⟨_,_,hg.pos,hf.pos,M.injective ?_⟩)
    rw [map_smul, map_smul]
    apply Complex.ext
    · simp [mul_comm]
    · rw [Complex.smul_im, Complex.smul_im, hf.slope w hr, hg.slope w hs, d]
      simp only [smul_eq_mul]; ring
  obtain ⟨u,tu,eu⟩ := hf.reach
  obtain ⟨v,tv,ev⟩ := hg.reach
  filter_upwards [eu, ev, (tu.prodMk tv).eventually
    (w.angle hr hs hne tan (Complex.reCLM.comp M.toContinuousLinearMap) m)]
    with x ex ey h le
  obtain ⟨ne,h'⟩ := h (show (M (r (u x))).re = (M (s (v x))).re by rw [ex, ey])
  have lt := le.lt_of_ne fun e => ne (M.injective (by rw [ex,ey,e]))
  obtain ⟨p, hp, hnp⟩ := not_subset.mp h'
  have on (l : ℂ →L[ℝ] ℝ) :
      l (M p) ∈ openSegment ℝ (l (M (r (u x)))) (l (M (s (v x)))) := by
    let a := (l.comp M.toContinuousLinearMap).toLinearMap.toAffineMap
    change a p ∈ openSegment ℝ (a _) (a _)
    rw [← image_openSegment]
    exact mem_image_of_mem _ hp
  rw [ex,ey] at on
  have hx : (M p).re ∈ openSegment ℝ x x := on Complex.reCLM
  rw [openSegment_same, mem_singleton_iff] at hx
  refine ⟨(M p).im, ?_, ?_⟩
  · rw [← openSegment_eq_Ioo lt]
    exact on Complex.imCLM
  · rintro ⟨q,hq,he⟩
    rw [← hx] at he
    exact hnp (M.injective (show M q = M p from he) ▸ hq)

/-- Encoding walls as a family of graphs, to the right of the vertex. -/
structure Right (V : Set ℂ) (z : ℂ) (G : Set (ℝ → ℝ)) : Prop where
  finite : G.Finite
  base {f : ℝ → ℝ} : f ∈ G → f z.re = z.im
  smooth {f : ℝ → ℝ} : f ∈ G → ∀ᶠ x in 𝓝 z.re, ContDiffAt ℝ ∞ f x
  cut {f : ℝ → ℝ} : f ∈ G → ∀ᶠ x in 𝓝[>] z.re, Complex.mk x (f x) ∉ V
  cover : ∀ᶠ p in 𝓝[frontier V] z, z.re < p.re → ∃ f ∈ G, f p.re = p.im
  angle {f g : ℝ → ℝ} : f ∈ G → g ∈ G → f ≠ g → deriv f z.re = deriv g z.re →
    ∀ᶠ x in 𝓝[>] z.re, f x ≤ g x → ∃ y ∈ Ioo (f x) (g x), Complex.mk x y ∉ V

lemma right (w : FrontierArcs V z R) (m : Transverse M R) :
    ∃ G, Right (M '' V) (M z) G := by
  let P := {r ∈ R | 0 < (M (deriv r 0)).re}
  let : Fintype P := (w.finite.sep _).fintype
  choose F hF using (fun r : P => w.curve r.property.1 r.property.2)
  refine ⟨range F, finite_range _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (hF i).base
  · rintro _ ⟨i,rfl⟩
    exact (hF i).smooth
  · rintro _ ⟨i,rfl⟩
    obtain ⟨u,tu,eu⟩ := (hF i).reach
    filter_upwards [eu, tu.eventually (w.cut i.property.1)] with x he h
    rwa [← he, M.injective.mem_set_image]
  · have ray : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ R, (M z).re < (M (r t)).re →
        ∃ f ∈ range F, f (M (r t)).re = (M (r t)).im := by
      refine (eventually_all_finite w.finite).mpr fun r hr => ?_
      rcases (m r hr).lt_or_gt with h|h
      · filter_upwards [right_of_pos (w.deriv_real M hr).neg.hasDerivWithinAt (neg_pos.mpr h)]
          with t ht hh
        exact (hh.not_ge (by rw [← w.base hr]; exact (neg_lt_neg_iff.mp ht).le)).elim
      · let i : P := ⟨r,hr,h⟩
        filter_upwards [(hF i).on.filter_mono nhdsWithin_le_nhds] with t ht _
        exact ⟨F i, mem_range_self _, ht.symm⟩
    obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ray
    rw [show frontier (M '' V) = M '' frontier V from (M.toHomeomorph.image_frontier V).symm,
      ← (show IsEmbedding M from M.toHomeomorph.isEmbedding).map_nhdsWithin_eq, eventually_map]
    filter_upwards [w.cover ε hε]
    rintro _ ⟨r,hr,t,ht,rfl⟩ e
    rcases ht.1.eq_or_lt with e0|hp
    · subst t
      rw [w.base hr] at e
      exact e.false.elim
    · exact h ⟨hp,ht.2⟩ _ hr e
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ ne
    exact (hF i).angle (hF j) w i.property.1 j.property.1 m
      (fun e => ne (congrArg F (Subtype.ext e)))

local notation "T" => Tileable (Sturdy patch)

private lemma Right.tile {G} (h : Right V z G) (op : IsOpen V)
    {A} (hA : A ∈ 𝓝 z) :
    ∃ s, T s ∧ s ⊆ V ∩ A ∧ (∀ w ∈ s, z.re < w.re) ∧
      ∀ᶠ w in 𝓝 z, w ∈ V → z.re ≤ w.re → w ∈ closure s := by
  have ten : Tendsto (fun p : ℝ × ℝ => Complex.mk p.1 p.2)
      (𝓝 z.re ×ˢ 𝓝 z.im) (𝓝 z) := by
    rw [← nhds_prod_eq]
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt
  obtain ⟨p,hp,q,hq,box⟩ := eventually_prod_iff.mp (ten.eventually
    ((eventually_mem_set.mpr hA).and (eventually_nhdsWithin_iff.mp h.cover)))
  obtain ⟨b,t,bt,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hq
  let H := insert (fun _ : ℝ => b) (insert (fun _ => t) G)
  let D := Complex.im ⁻¹' Ioo b t
  have od : IsOpen D := isOpen_Ioo.preimage Complex.continuous_im
  have lb : (fun _ => b) ∈ H := mem_insert _ _
  have ub : (fun _ => t) ∈ H := mem_insert_of_mem _ (mem_insert _ _)
  have inc : G ⊆ H := (subset_insert _ _).trans (subset_insert _ _)
  have sc : Screen (V ∩ D) z.re H := by
    refine ⟨(h.finite.insert _).insert _, ?_, ?_, ?_, ?_, ?_⟩
    · rintro f (rfl|rfl|hf)
      · exact Eventually.of_forall fun _ => contDiffAt_const
      · exact Eventually.of_forall fun _ => contDiffAt_const
      · exact h.smooth hf
    · rintro f (rfl|rfl|hf)
      · exact Eventually.of_forall fun _ m => m.2.1.false
      · exact Eventually.of_forall fun _ m => m.2.2.false
      · exact (h.cut hf).mono fun _ hh m => hh m.1
    · filter_upwards [hp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x px hx y hy
      have m : Complex.mk x y ∈ (Complex.im ⁻¹' Icc b t) :=
        closure_minimal (show V ∩ D ⊆ Complex.im ⁻¹' Icc b t from
          fun _ w => Ioo_subset_Icc_self w.2)
          (isClosed_Icc.preimage Complex.continuous_im) (frontier_subset_closure hy)
      rcases m.1.eq_or_lt with e|l
      · exact ⟨_,lb,e⟩
      rcases m.2.eq_or_lt with e|u
      · exact ⟨_,ub,e.symm⟩
      have he : Complex.mk x y ∈ frontier V ∩ D := by
        rw [← frontier_inter_open_inter od]
        exact ⟨hy,l,u⟩
      obtain ⟨f,hf,fe⟩ := (box px (sub ⟨l,u⟩)).2 he.1 hx
      exact ⟨_,inc hf,fe⟩
    · exact Eventually.of_forall fun x y m => ⟨_,lb,_,ub,m.2⟩
    · intro f g hf hg ne e d
      by_cases m : f z.re = z.im
      · have good : ∀ k ∈ H, k z.re = z.im → k ∈ G := by
          rintro k (rfl|rfl|hk) e'
          exacts [(bt.1.ne e').elim, (bt.2.ne' e').elim, hk]
        filter_upwards [h.angle (good _ hf m) (good _ hg (e.symm.trans m)) ne d] with x hx le
        obtain ⟨y,hy,yv⟩ := hx le
        exact ⟨y,hy,fun i => yv i.1⟩
      have kst : ∀ k ∈ H, k z.re ≠ z.im → ∀ x, k x = k z.re := by
        rintro k (rfl|rfl|hk) e' x
        exacts [rfl,rfl,(e' (h.base hk)).elim]
      exact (ne (funext fun x => by rw [kst f hf m, kst g hg (e ▸ m),e])).elim
  obtain ⟨u,hu,topr,pt⟩ := ((sc.tileable (op.inter od)).and
    ((eventually_mem_nhdsWithin).and (Band.stretch' hp))).exists
  refine ⟨_,hu, fun w hw => ⟨hw.2.1, (box (pt w.re (Ioo_subset_Icc_self hw.1))
    (sub hw.2.2)).1⟩, fun _ hw => hw.1.1, ?_⟩
  filter_upwards [od.mem_nhds (show z ∈ D from bt),
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds topr)] with w hw hwr wv le
  exact stripe_closure (op.inter od) topr ⟨wv,hw⟩ ⟨le,hwr.le⟩

private lemma half (w : FrontierArcs V z R) (op : IsOpen V) (m : Transverse M R) {A} (hA : A ∈ 𝓝 z) :
    ∃ s, T s ∧ s ⊆ V ∩ A ∧ (∀ p ∈ s, (M z).re < (M p).re) ∧
      ∀ᶠ p in 𝓝 z, p ∈ V → (M z).re ≤ (M p).re → p ∈ closure s := by
  obtain ⟨G,h⟩ := w.right m
  obtain ⟨s,hs,sub,d,k⟩ := h.tile (M.isOpenMap _ op)
    (show M.symm ⁻¹' A ∈ 𝓝 (M z) from M.symm.continuous.continuousAt (by simpa))
  refine ⟨_,hs.transport (.cle M.symm) rfl, ?_, ?_, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨⟨x,hx,rfl⟩,ha⟩ := sub hp
    exact ⟨by simpa, ha⟩
  · rintro _ ⟨p,hp,rfl⟩
    simpa using d p hp
  · filter_upwards [M.continuous.continuousAt.eventually k] with p hp pv le
    simpa using (mapsTo_image M.symm s).closure M.symm.continuous
      (hp (mem_image_of_mem _ pv) le)

lemma tile (w : FrontierArcs V z R) (op : IsOpen V) {A} (hA : A ∈ 𝓝 z) :
    ∃ s, T s ∧ s ⊆ V ∩ A ∧ s ∈ 𝓝[V] z := by
  obtain ⟨M,m⟩ := w.transverse
  let N := M.trans (ContinuousLinearEquiv.neg ℝ)
  have hn : Transverse N R := fun r hr => neg_ne_zero.mpr (m r hr)
  obtain ⟨s,hs,sub,d,k⟩ := w.half op m hA
  obtain ⟨t,ht,sub',d',k'⟩ := w.half op hn hA
  have hd : Disjoint s t := disjoint_left.mpr fun {p} hp hq =>
    (d p hp).not_gt (neg_lt_neg_iff.mp (d' p hq))
  refine ⟨(V ∩ A) ∩ closure (s ∪ t), (hs.union ht hd).dense
    (subset_inter (union_subset sub sub') subset_closure) inter_subset_right,
    inter_subset_left, ?_⟩
  refine inter_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hA)) ?_
  rw [closure_union]
  refine eventually_mem_set.mp (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [k,k'] with p h h' pv
  exact (le_total (M z).re (M p).re).imp (h pv) (fun e => h' pv (neg_le_neg e))

end FrontierArcs

/-- A triangle lying in a chart and regular there. No orientation imposed yet. -/
def Brick (c : Coordinates S) (p : ℂ → S) : Prop :=
  ∃ a, MapsTo p patch (c.src a) ∧ ∃ f, EqOn (c.read a ∘ p) f patch ∧ Sturdy patch f

variable {p : ℂ → S}

lemma Brick.inj (h : Brick c p) : InjOn p patch := by
  obtain ⟨a,_,f,hf,r⟩ := h
  intro x hx y hy e
  apply r.inj hx hy
  rw [← hf hx, ← hf hy, Function.comp_apply, Function.comp_apply, e]

lemma Brick.comp (h : Brick c p) {t : ℂ → ℂ} (ht : Sturdy patch t)
    (hm : MapsTo t patch patch) : Brick c (p ∘ t) := by
  obtain ⟨a,hp,f,hf,r⟩ := h
  exact ⟨a, hp.comp hm, _, fun _ hz => hf (hm hz), r.comp ht hm⟩

/-- `U` admits weak tilings locally. -/
lemma Cutting.tile_near [T2Space S] (h : Cutting c U) (hx : x ∈ closure U) :
    ∃ s ⊆ U, Tileable (Brick c) s ∧ s ∈ 𝓝[U] x := by
  obtain ⟨A,hA,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (h.decode_closure (c.center x))
  obtain ⟨K,hK,kc,ks⟩ := exists_mem_nhds_isClosed_subset hA
  obtain ⟨R,w⟩ := h.starry hx
  obtain ⟨s,hs,su,sn⟩ := w.tile (h.view x) hK
  have sc : closure s ⊆ c.view x (closure U) :=
    (subset_inter ((closure_minimal (su.trans inter_subset_right) kc).trans ks)
      (closure_mono (su.trans inter_subset_left))).trans sub
  refine ⟨c.write x '' s, image_subset_iff.mpr (fun z hz => (c.decode (su hz).1).2.1),
    hs.image ((c.continuous_write _ _).mono sc)
      ((show LeftInvOn (c.read x) (c.write x) s from fun z hz => (c.decode (su hz).1).2.2).injOn)
      ?_, ?_⟩
  · exact fun f hf fm =>
      ⟨x, fun _ hz => (c.decode (sc (fm hz))).1,
        f, fun _ hz => (c.decode (sc (fm hz))).2.2, hf⟩
  · rw [← c.map (c.center x), mem_map] at sn
    filter_upwards [sn, mem_nhdsWithin_of_mem_nhds ((c.source x).mem_nhds (c.center x))]
      with y hy hy' using ⟨_,hy,c.write_read hy'⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
