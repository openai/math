module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.LocalTiling
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Extension
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.DyadicRefinement
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.PlanarFan

/-!
# Recut a triangle along one level set

*Arithmetic estimates* §C7 (6518), smooth triangulation.
Key local-to-global step. A regular level, also transverse to edges of Textile's
dyadic subdivision, recuts the triangle into tileable parts. Thus we can *prune*
a finite family of tiles along generic levels of chart bumps, without developing a
Sard theorem in dimension 2 → 1. Uses the same sweep as in Tiling: the original
triangle edges supplemented by implicit graphs will control the frontier on a panel,
sweeping in one of the two coordinate directions.

Credit Mathlib (incl. Jacobian Sard lemma; also used e.g. Geo.Analytic.Normalization);
MetricMesh.Panel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

open MeasureTheory

namespace Recut

local notation "T" => Tileable (Sturdy patch)
variable {U : Set ℂ} {a b c : ℝ}

private lemma join (op : IsOpen U) (ab : a < b) (bc : b < c)
    (h : T (stripe a b U)) (h' : T (stripe b c U)) : T (stripe a c U) := by
  refine (h.union h' (disjoint_left.mpr fun _ hl hr => hl.1.2.not_gt hr.1.1)).dense ?_ ?_
  · exact union_subset
      (fun _ hz => ⟨Ioo_subset_Ioo_right bc.le hz.1,hz.2⟩)
      (fun _ hz => ⟨Ioo_subset_Ioo_left ab.le hz.1,hz.2⟩)
  · rw [closure_union]
    intro z hz
    rcases le_total z.re b with h|h
    · exact Or.inl (stripe_closure op ab hz.2 ⟨hz.1.1.le,h⟩)
    · exact Or.inr (stripe_closure op bc hz.2 ⟨h,hz.1.2.le⟩)

private lemma sweep (op : IsOpen U)
    (left : ∀ x, ∀ᶠ y in 𝓝[<] x, T (stripe y x U))
    (right : ∀ x, ∀ᶠ y in 𝓝[>] x, T (stripe x y U))
    (ab : a < b) : T (stripe a b U) := by
  let S := {x ∈ Ioc a b | T (stripe a x U)}
  have ne : S.Nonempty := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ab)).and (right a)).exists
  have hi : b ∈ upperBounds S := fun _ hx => hx.1.2
  let x := sSup S
  have hx : IsLUB S x := isLUB_csSup ne ⟨_,hi⟩
  obtain ⟨y,hy,t⟩ := ((hx.frequently_mem ne).and_eventually
    ((eventually_nhdsWithin_iff.mp (left x)).filter_mono nhdsWithin_le_nhds)).exists
  have ax : a < x := hy.1.1.trans_le (hx.1 hy)
  have tx : T (stripe a x U) := by
    rcases (hx.1 hy).eq_or_lt with rfl|yx
    · exact hy.2
    · exact join op hy.1.1 yx hy.2 (t yx)
  rcases (hx.2 hi).eq_or_lt with xb|xb
  · rwa [← xb]
  obtain ⟨z,⟨xz,zb⟩,tz⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT xb)).and (right x)).exists
  exact False.elim <| xz.not_ge (hx.1 ⟨⟨ax.trans xz,zb⟩,join op ax xz tx tz⟩)

/-- Two-sided screen with transverse crossings. -/
private structure Curtain (U : Set ℂ) (a : ℝ) (G : Set (ℝ → ℝ)) : Prop where
  finite : G.Finite
  smooth {f} : f ∈ G → ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x
  avoid {f} : f ∈ G → ∀ᶠ x in 𝓝 a, Complex.mk x (f x) ∉ U
  walls : ∀ᶠ x in 𝓝[≠] a, ∀ y, Complex.mk x y ∈ frontier U → ∃ f ∈ G, f x = y
  bounds {x y} : Complex.mk x y ∈ U → ∃ f ∈ G, ∃ g ∈ G, y ∈ Ioo (f x) (g x)
  separate {f g} : f ∈ G → g ∈ G → f a = g a → deriv f a = deriv g a → f = g

variable {G : Set (ℝ → ℝ)}

private lemma Curtain.right (h : Curtain U a G) (op : IsOpen U) :
    ∀ᶠ b in 𝓝[>] a, T (stripe a b U) := by
  refine Screen.tileable (G := G) ⟨h.finite, h.smooth, fun hf =>
    (h.avoid hf).filter_mono nhdsWithin_le_nhds,
    h.walls.filter_mono (nhdsGT_le_nhdsNE _), Eventually.of_forall (fun _ _ => h.bounds),
    fun hf hg ne e d => (ne (h.separate hf hg e d)).elim⟩ op

private lemma Curtain.left (h : Curtain U a G) (op : IsOpen U) :
    ∀ᶠ b in 𝓝[<] a, T (stripe b a U) := by
  let N := Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)
  have e (x y) : N ⟨x,y⟩ = ⟨-x,y⟩ := Complex.ext rfl (neg_neg _)
  have t : Tendsto Neg.neg (𝓝 (-a)) (𝓝 a) := by simpa using continuous_neg.tendsto (-a)
  have t' : Tendsto Neg.neg (𝓝[≠] (-a)) (𝓝[≠] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (t.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hx hn => hx (neg_eq_iff_eq_neg.mp hn))
  let F (f : ℝ → ℝ) x := f (-x)
  have k : Curtain (N ⁻¹' U) (-a) (F '' G) := by
    refine ⟨h.finite.image _, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨f,hf,rfl⟩
      filter_upwards [t.eventually (h.smooth hf)] with x hx using
        hx.comp x (by fun_prop)
    · rintro _ ⟨f,hf,rfl⟩
      simpa only [mem_preimage,e] using t.eventually (h.avoid hf)
    · rw [← show _ = frontier (N ⁻¹' U) from N.toHomeomorph.preimage_frontier U]
      filter_upwards [t'.eventually h.walls] with x hx y hy
      change N _ ∈ frontier U at hy
      rw [e] at hy
      obtain ⟨f,hf,hx⟩ := hx _ hy
      exact ⟨_,mem_image_of_mem _ hf,hx⟩
    · intro x y hy
      rw [mem_preimage,e] at hy
      obtain ⟨f,hf,g,hg,r⟩ := h.bounds hy
      exact ⟨_,mem_image_of_mem _ hf,_,mem_image_of_mem _ hg,r⟩
    · rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ e d
      simp only [F,neg_neg,deriv_comp_neg,neg_inj] at e d
      exact congrArg F (h.separate hf hg e d)
  filter_upwards [tendsto_neg_nhdsLT.eventually (k.right (op.preimage N.continuous))]
    with b hb
  apply hb.transport (.cle N)
  have : stripe (-a) (-b) (N ⁻¹' U) = N ⁻¹' stripe b a U := by
    ext z
    change (z.re ∈ Ioo (-a) (-b) ∧ N z ∈ U) ↔ (-z.re ∈ Ioo b a ∧ N z ∈ U)
    refine and_congr ?_ Iff.rfl
    rw [mem_Ioo, mem_Ioo, ← neg_lt_neg_iff (b := -a), ← neg_lt_neg_iff (a := -b)]
    rw [neg_neg, neg_neg, and_comm]
  rw [this,image_preimage_eq _ N.surjective]

variable {f : ℂ → ℝ} {z : ℂ} {k : ℝ}

private lemma partial_continuous (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    Continuous (fun z => fderiv ℝ f z v) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma sound (hf : ContDiff ℝ ∞ f) (h : fderiv ℝ f z Complex.I ≠ 0) :
    Sound (fun w => Complex.mk w.re (f w)) z := by
  refine .mk (smooth_pair Complex.reCLM.contDiff.contDiffAt hf.contDiffAt) ?_
  have d := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    (Complex.reCLM.hasFDerivAt.prodMk ((hf.differentiable (by simp) z).hasFDerivAt))
  change HasFDerivAt (fun w => Complex.mk w.re (f w)) _ _ at d
  rw [d.fderiv,det_two]
  simpa

private lemma graph (hf : ContDiff ℝ ∞ f) (h : fderiv ℝ f z Complex.I ≠ 0) (hz : f z = k) :
    ∃ g : ℝ → ℝ, g z.re = z.im ∧
      (∀ᶠ x in 𝓝 z.re, ContDiffAt ℝ ∞ g x ∧ f ⟨x,g x⟩ = k) ∧
      (∀ᶠ w in 𝓝 z, f w = k → g w.re = w.im) := by
  obtain ⟨e,ee,m⟩ := (sound hf h).choose_spec.chart
  let p (x : ℝ) : ℂ := ⟨x,k⟩
  have ps (x) : ContDiffAt ℝ ∞ p x := smooth_pair contDiffAt_id contDiffAt_const
  have pe : p z.re = e z := by rw [ee]; exact Complex.ext rfl hz.symm
  refine ⟨fun x => (e.symm (p x)).im, by dsimp only; rw [pe,e.left_inv m], ?_, ?_⟩
  · have ht : Tendsto p (𝓝 z.re) (𝓝 (e z)) := pe ▸ (ps _).continuousAt
    filter_upwards [ht.eventually (e.open_target.mem_nhds (e.map_source m)),
      (((partial_continuous hf Complex.I).tendsto _).comp
      ((e.tendsto_symm m).comp ht)).eventually (eventually_ne_nhds h)] with x hx d
    obtain ⟨s,hs⟩ := (show Sound e (e.symm (p x)) from ee.symm ▸ sound hf d)
    refine ⟨Complex.imCLM.contDiff.contDiffAt.comp x
      ((Signed.symm hx hs).smooth.comp x (ps _)), ?_⟩
    have e' := e.right_inv hx
    rw [ee] at e'
    have : Complex.mk x (e.symm (p x)).im = e.symm (p x) :=
      Complex.ext (by have a := congrArg Complex.re e'.symm; exact a) rfl
    rw [this]
    exact congrArg Complex.im e'
  · filter_upwards [e.open_source.mem_nhds m] with w hw r
    rw [show p w.re = e w from by rw [ee]; exact Complex.ext rfl r.symm, e.left_inv hw]

private def Vertical (f : ℂ → ℝ) (k : ℝ) :=
  ∀ z ∈ patch, f z = k → fderiv ℝ f z Complex.I ≠ 0

private lemma walls (hf : ContDiff ℝ ∞ f) (v : Vertical f k) (a : ℝ) :
    ∃ G : Set (ℝ → ℝ), G.Finite ∧
      (∀ g ∈ G, ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ g x ∧ f ⟨x,g x⟩ = k) ∧
      InjOn (fun g => g a) G ∧
      ∀ᶠ x in 𝓝 a, ∀ z ∈ patch, z.re = x → f z = k → ∃ g ∈ G, g x = z.im := by
  let K := patch ∩ f ⁻¹' {k}
  let A := K ∩ Complex.re ⁻¹' {a}
  choose! g val sm cover using fun z (hz : z ∈ A) => graph hf (v z hz.1.1 hz.1.2) hz.1.2
  have ck : IsCompact K :=
    isCompact_patch.inter_right (isClosed_singleton.preimage hf.continuous)
  have ca : IsCompact A := ck.inter_right (isClosed_singleton.preimage Complex.continuous_re)
  let B z := interior {w : ℂ | f w = k → g z w.re = w.im}
  obtain ⟨D,sub,cov⟩ := ca.elim_nhds_subcover B fun z hz =>
    interior_mem_nhds.mpr (cover z hz)
  refine ⟨_,D.finite_toSet.image g, ?_, ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [← show z.re = a from (sub z hz).2]
    exact sm z (sub z hz)
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ e
    have ez : z.re = a := (sub z hz).2
    have ew : w.re = a := (sub w hw).2
    refine congrArg g (Complex.ext (ez.trans ew.symm) ?_)
    rw [← val z (sub z hz), ← val w (sub w hw), ez, ew]
    exact e
  · have op : IsOpen (⋃ z ∈ D, B z) := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_interior
    have hn : a ∉ Complex.re '' (K \ ⋃ z ∈ D, B z) :=
      fun ⟨_,hw,e⟩ => hw.2 (cov ⟨hw.1,e⟩)
    filter_upwards [((ck.diff op).image Complex.continuous_re).isClosed.isOpen_compl.mem_nhds hn]
      with x hx z hz ez ek
    have hz' : z ∈ ⋃ z ∈ D, B z := by
      by_contra h
      exact hx ⟨z,⟨⟨hz,ek⟩,h⟩,ez⟩
    obtain ⟨w,hw,m⟩ := mem_iUnion₂.mp hz'
    exact ⟨_,mem_image_of_mem _ hw,ez ▸ interior_subset m ek⟩

private def along (f : ℂ → ℝ) (b : ℝ → ℝ) (x : ℝ) := f ⟨x,b x⟩

private lemma deriv_along (hf : ContDiff ℝ ∞ f) {b : ℝ → ℝ}
    (hb : ContDiffAt ℝ ∞ b a) :
    deriv (along f b) a = fderiv ℝ f ⟨a,b a⟩ ⟨1,deriv b a⟩ := by
  have hd : HasDerivAt (fun x => Complex.mk x (b x)) ⟨1,deriv b a⟩ a := by
    simp_rw [Complex.mk_eq_add_mul_I]
    exact (hasDerivAt_id' a).ofReal_comp.add
      ((hb.differentiableAt (by simp)).hasDerivAt.ofReal_comp.mul_const _)
  exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt a hd).deriv

private def ceiling (x : ℝ) := 1-x
private def edges : Set (ℝ → ℝ) := {0, ceiling}

private lemma edges_smooth {b : ℝ → ℝ} (hb : b ∈ edges) : ContDiff ℝ ∞ b := by
  rcases hb with rfl|rfl
  · exact contDiff_const
  · exact contDiff_const.sub contDiff_id

private lemma edges_sep {b c : ℝ → ℝ} (hb : b ∈ edges) (hc : c ∈ edges)
    (d : deriv b a = deriv c a) : b = c := by
  have : deriv ceiling a = -1 := by unfold ceiling; simp
  rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> first | rfl | simp [this] at d

variable {V : Set ℝ}

def Half (k : ℝ) (V : Set ℝ) := V = Iio k ∨ V = Ioi k

lemma Half.op (h : Half k V) : IsOpen V := by
  rcases h with rfl|rfl
  exacts [isOpen_Iio, isOpen_Ioi]

private lemma Half.endpt (h : Half k V) {x} (hx : x ∈ closure V) : x ∉ V ↔ x = k := by
  rcases h with rfl|rfl
  · rw [closure_Iio] at hx
    exact not_lt.trans ⟨fun le => (mem_Iic.mp hx).antisymm le, ge_of_eq⟩
  · rw [closure_Ioi] at hx
    exact not_lt.trans ⟨fun le => le.antisymm (mem_Ici.mp hx), le_of_eq⟩

private def Regular (f : ℝ → ℝ) (k : ℝ) :=
  ∀ a, f a = k → deriv f a ≠ 0

private lemma curtain (hf : ContDiff ℝ ∞ f) (v : Vertical f k) (h : Half k V)
    (reg : ∀ b ∈ edges, Regular (along f b) k) (a : ℝ) :
    ∃ G, Curtain (interior patch ∩ f ⁻¹' V) a G := by
  obtain ⟨G,fin,sm,inj,cov⟩ := walls hf v a
  have bot : (0 : ℝ → ℝ) ∈ G ∪ edges := .inr (.inl rfl)
  have top : ceiling ∈ G ∪ edges := .inr (.inr rfl)
  refine ⟨_,fin.union (show edges.Finite from (finite_singleton _).insert _),?_,?_,?_,?_,?_⟩
  · rintro g (hg|hg)
    · exact (sm g hg).mono fun _ => And.left
    · exact Eventually.of_forall fun _ => (edges_smooth hg).contDiffAt
  · rintro g (hg|hg)
    · filter_upwards [sm g hg] with x hx m
      exact (h.endpt (subset_closure m.2)).mpr hx.2 m.2
    · refine Eventually.of_forall fun x m => ?_
      obtain ⟨_,l,r⟩ := mem_interior_patch.mp m.1
      rcases hg with rfl|rfl
      · exact lt_irrefl _ l
      · simp [ceiling] at r
  · have op := isOpen_interior (s := patch) |>.inter (h.op.preimage hf.continuous)
    have n : ∀ᶠ x in 𝓝[≠] a, x ≠ 0 := by
      by_cases e : a = 0
      · rw [e]
        exact eventually_mem_nhdsWithin
      · exact eventually_ne_nhdsWithin e
    filter_upwards [cov.filter_mono nhdsWithin_le_nhds,n] with x hx ne y m
    have p := closure_minimal (inter_subset_left.trans interior_subset)
      isCompact_patch.isClosed m.1
    rcases mem_patch.mp p with ⟨l,b,t⟩
    rcases (show 0 ≤ y from b).eq_or_lt with e|b
    · exact ⟨_,bot,e⟩
    rcases (show x+y ≤ 1 from t).eq_or_lt with e|t
    · exact ⟨_,top,by unfold ceiling; rw [← e]; ring⟩
    have i := mem_interior_patch.mpr ⟨lt_of_le_of_ne l (Ne.symm ne),b,t⟩
    have val := (show MapsTo f _ V from fun _ m => m.2).closure hf.continuous m.1
    obtain ⟨g,hg,e⟩ := hx _ p rfl ((h.endpt val).mp fun q =>
      m.2 (op.interior_eq.symm ▸ (show _ ∈ _ from ⟨i,q⟩)))
    exact ⟨g,.inl hg,e⟩
  · intro x y m
    obtain ⟨_,b,t⟩ := mem_interior_patch.mp m.1
    exact ⟨_,bot,_,top,b,lt_sub_iff_add_lt'.mpr t⟩
  · have cross {g b} (hg : g ∈ G) (hb : b ∈ edges) (e : g a = b a)
        (d : deriv g a = deriv b a) : False := by
      have eq : along f g =ᶠ[𝓝 a] fun _ => k := (sm g hg).mono fun _ => And.right
      apply reg b hb a (by rw [along,← e]; exact eq.eq_of_nhds)
      rw [deriv_along hf (edges_smooth hb).contDiffAt,← d,← e,
        ← deriv_along hf (sm g hg).self_of_nhds.1,eq.deriv_eq,deriv_const]
    rintro g b (hg|hg) (hb|hb) e d
    · exact inj hg hb e
    · exact (cross hg hb e d).elim
    · exact (cross hb hg e.symm d.symm).elim
    · exact edges_sep hg hb d

private lemma regular {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    ∀ᵐ k, Regular g k := by
  let s := {x | deriv g x = 0}
  have m : volume (g '' s) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (fun x _ => (hg x).hasDerivAt.hasFDerivAt.hasFDerivWithinAt)
    intro x hx
    simp [show deriv g x = 0 from hx,ContinuousLinearMap.det]
  filter_upwards [compl_mem_ae_iff.mpr m] with k hk x e d
  exact hk ⟨x,d,e⟩

def Halves (f : ℂ → ℝ) (k : ℝ) :=
  ∀ V, Half k V → T (interior patch ∩ f ⁻¹' V)

private lemma vertical (hf : ContDiff ℝ ∞ f) :
    ∀ᵐ k, Vertical f k → Halves f k := by
  have : ∀ᵐ k, ∀ b ∈ edges, Regular (along f b) k := by
    rw [(show edges.Finite from (finite_singleton _).insert _).eventually_all]
    exact fun b hb => regular fun _ => (hf.contDiffAt.comp _
      (smooth_pair contDiffAt_id (edges_smooth hb).contDiffAt)).differentiableAt (by simp)
  filter_upwards [this] with k reg v V h
  choose G c using curtain hf v h reg
  have op := isOpen_interior (s := patch) |>.inter (h.op.preimage hf.continuous)
  have t := sweep op (fun x => (c x).left op) (fun x => (c x).right op) zero_lt_one
  rwa [stripe,inter_eq_self_of_subset_right] at t
  · exact fun z hz => by
      obtain ⟨l,b,t⟩ := mem_interior_patch.mp hz.1
      exact ⟨l,(lt_add_of_pos_right _ b).trans t⟩

private def Stable (f : ℂ → ℝ) (k : ℝ) :=
  ∃ v ∈ ({1,Complex.I} : Set ℂ), ∀ z ∈ patch, f z = k → fderiv ℝ f z v ≠ 0

private lemma stable (hf : ContDiff ℝ ∞ f) :
    ∀ᵐ k, Stable f k → Halves f k := by
  filter_upwards [vertical hf,vertical (hf.comp mirror.contDiff)] with k h h'
  rintro ⟨v,hv,d⟩
  rcases hv with rfl|rfl
  · have m : MapsTo mirror patch patch := by
      rw [← closure_interior_patch]
      exact MapsTo.closure (fun _ => mirror_interior) mirror.continuous
    have ev : Vertical (f ∘ mirror) k := by
      intro z hz e
      rw [(((hf.differentiable (by simp) _).hasFDerivAt).comp _ mirror.hasFDerivAt).fderiv]
      have : mirror Complex.I = 1 := by simp [mirror]
      change fderiv ℝ f _ (mirror _) ≠ _
      rw [this]
      exact d _ (m hz) e
    intro V hV
    apply (h' ev V hV).transport (.cle mirror)
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨mirror_interior hz.1,hz.2⟩
    · intro z hz
      refine ⟨mirror.symm z,⟨mirror_interior hz.1,?_⟩,mirror.apply_symm_apply z⟩
      simpa using hz.2
  · exact h d

private lemma subdivide (hf : ContDiff ℝ ∞ f)
    (reg : ∀ z ∈ patch, f z = k → fderiv ℝ f z ≠ 0) :
    ∃ n, ∀ u : Panel n, Stable (f ∘ u.map) k := by
  let V : Set ℂ := {1,Complex.I}
  let A (v : V) := {z | f z ≠ k} ∪ {z | fderiv ℝ f z v ≠ 0}
  have op (v) : IsOpen (A v) :=
    (isOpen_ne_fun hf.continuous continuous_const).union
      (isOpen_ne_fun (partial_continuous hf _) continuous_const)
  have cov : patch ⊆ ⋃ v, A v := by
    intro z hz
    have o : (1:ℂ) ∈ V := .inl rfl
    rw [mem_iUnion]
    by_contra! h
    have e : f z = k := by_contra fun ne => h ⟨1,o⟩ (.inl ne)
    have d (w) (hw : w ∈ V) : fderiv ℝ f z w = 0 := by_contra fun ne => h ⟨w,hw⟩ (.inr ne)
    apply reg z hz e
    ext w
    rw [← w.re_add_im, ← mul_one (w.re : ℂ), ← Complex.real_smul, ← Complex.real_smul,
      map_add,map_smul,map_smul,d _ o,d _ (.inr rfl)]
    simp
  obtain ⟨r,hr,leb⟩ := lebesgue_number_lemma_of_metric isCompact_patch op cov
  obtain ⟨n,hn⟩ := (tendsto_step.eventually (gt_mem_nhds (half_pos hr))).exists
  refine ⟨n,fun u => ?_⟩
  have zl : 0 ∈ patch := mem_patch.mpr (by simp)
  obtain ⟨v,sub⟩ := leb _ (u.mapsTo zl)
  refine ⟨_,v.property,fun z hz e => ?_⟩
  have dist := u.dist_le (mem_image_of_mem _ hz) (mem_image_of_mem _ zl)
  have m := sub (Metric.mem_ball.mpr (dist.trans_lt (by
    simpa only [mul_comm] using (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hn)))
  have d : fderiv ℝ f (u.map z) v ≠ 0 := m.resolve_left (fun ne => ne e)
  rw [(((hf.differentiable (by simp) _).hasFDerivAt).comp z (u.hasFDerivAt z)).fderiv,
    ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  exact smul_ne_zero u.scale_ne d

variable {ι S : Type} [Finite ι] [TopologicalSpace S] [T2Space S]

lemma intersect {P : (ℂ → S) → Prop} {s V : Set S} {t : ι → ℂ → S}
    (h : Tiling P s t)
    (openV : ∀ x ∈ s ∩ V, V ∈ 𝓝[s] x)
    (inj : ∀ i, InjOn (t i) patch)
    (comp : ∀ i g, Sturdy patch g → MapsTo g patch patch → P (t i ∘ g))
    (tile : ∀ i, T (interior patch ∩ t i ⁻¹' V)) :
    Tileable P (s ∩ V) := by
  let D (i) := interior patch ∩ t i ⁻¹' V
  let A (i) := t i '' D i
  have tt (i) : Tileable P (A i) := by
    have sub : closure (D i) ⊆ patch :=
      closure_minimal (inter_subset_left.trans interior_subset) isCompact_patch.isClosed
    exact (tile i).image ((h.continuous i).mono sub)
      ((inj i).mono (subset_closure.trans sub))
      (fun g hg m => comp i g hg (m.mono_right sub))
  refine (Tileable.iUnion (fun i j ne => (h.apart ne).mono
    (image_mono inter_subset_left) (image_mono inter_subset_left)) tt).dense
    (iUnion_subset fun i => image_subset_iff.mpr fun z hz => ⟨h.maps i hz.1,hz.2⟩) ?_
  intro x hx
  obtain ⟨i,z,hz,rfl⟩ := h.cover hx.1
  have : (𝓝[interior patch] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_interior_patch])
  have tend := (h.continuous i z hz).mono interior_subset
  refine isClosed_closure.mem_of_tendsto tend ?_
  filter_upwards [eventually_mem_nhdsWithin,
    tend.tendsto_nhdsWithin (h.maps i) (openV _ hx)] with w hw hv
  exact subset_closure (mem_iUnion.mpr ⟨i,w,⟨hw,hv⟩,rfl⟩)

private lemma panels (n : ℕ) :
    Tiling (Sturdy patch) (interior patch) (Panel.map (n := n)) where
  good u := by
    refine ⟨fun {z} _ => Sound.mk u.contDiff.contDiffAt ?_,u.bijective.1.injOn⟩
    rw [(u.hasFDerivAt z).fderiv]
    change LinearMap.det (u.scale • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) ≠ 0
    simp [LinearMap.det_smul,u.scale_ne]
  continuous u := u.continuous.continuousOn
  maps u := u.mapsTo_interior
  apart := fun _ _ ne => disjoint_left.mpr (by
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    exact ne (Panel.eq_of_mem_interior hz (interior_subset hw) e.symm).1)
  cover hz := Panel.cover n (interior_subset hz)

/-- For almost every `k`, if `k` is a regular value on `patch`, then both the
sublevel and superlevel are tileable. -/
lemma halves (hf : ContDiff ℝ ∞ f) :
    ∀ᵐ k, (∀ z ∈ patch, f z = k → fderiv ℝ f z ≠ 0) → Halves f k := by
  have : ∀ᵐ k, ∀ n, ∀ u : Panel n, Stable (f ∘ u.map) k → Halves (f ∘ u.map) k :=
    ae_all_iff.mpr (fun _ => ae_all_iff.mpr fun u => stable (hf.comp u.contDiff))
  filter_upwards [this] with k s reg V h
  obtain ⟨n,st⟩ := subdivide hf reg
  have t := panels n
  exact intersect t (fun _ hz => mem_nhdsWithin_of_mem_nhds
    ((h.op.preimage hf.continuous).mem_nhds hz.2))
    (fun u => (t.good u).inj) (fun u _ => (t.good u).comp)
    (fun u => s _ u (st u) _ h)

end Recut

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
