module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.MarkedTiling
import all OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.LocalTiling
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-!
# Lips of the cut: walls and incident tiles

*Arithmetic estimates* §C7 (6518), smooth triangulation.

`Piece.parade` supplies a tiling with arbitrary markings and no
hanging vertices. Off the marked vertices, an interior edge point
has one incident tile over the frontier, two over the core.
For this:
* Away from finitely many exceptional points (also marked),
  we produce a submersive barrier through any frontier point.
* Rays pointing strictly left from a tile edge lift into the tile.
  Thus no three tiles meet in this way. Two would let us lift
  generic lines, incompatible with a barrier (normality!).
* A tile alone can't cover a neighborhood of a core point on its
  edge, by local invertibility.

Consequently by connectedness, each whole open edge is over
the frontier, or matches another whole open edge.
`Parade.bindings` supplies this mesh data (excluding parameters).
Rim edges cover the border since it has no isolated points.
Indeed an isolated point, viewed in the ambient chart, would
yield core coverage of a punctured disk despite the outgoing cut.

Uses MetricMesh.Patch; related e.g. MetricMesh.Fan (`det_two` —
here we also use Mathlib's general determinant theorems).
Private import-all of Sectors to reuse its curve-solving proof,
already transitive import. Also uses Curves.PathTopology for punctured
disk connectivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {c : Coordinates S} {U : Set S} {π : T → S}

/-- Barrier witness in one chart. -/
def Wall (c : Coordinates S) (U : Set S) (x : S) :=
  ∃ (a : S), x ∈ c.src a ∧ ∃ g : ℂ → ℝ,
    ContDiffAt ℝ ∞ g (c.read a x) ∧
    g (c.read a x) = 0 ∧ fderiv ℝ g (c.read a x) ≠ 0 ∧
    ∀ᶠ w in 𝓝 (c.read a x), w ∈ c.view a U → g w ≠ 0

private lemma graph_diff (M : ℂ ≃L[ℝ] ℂ) {f : ℝ → ℝ} {z}
    (h : DifferentiableAt ℝ f (M z).re) :
    fderiv ℝ (fun w => (M w).im - f (M w).re) z ≠ 0 := by
  have d := Complex.imCLM.hasFDerivAt.comp z M.hasFDerivAt
  have d' := h.hasFDerivAt.comp z (Complex.reCLM.hasFDerivAt.comp z M.hasFDerivAt)
  refine (d.sub d').fderiv.trans_ne ?_
  intro e
  have := DFunLike.congr_fun e (M.symm Complex.I)
  simp at this

private lemma arc_wall {x : S} {R : Set (ℝ → ℂ)} {r}
    (h : FrontierArcs (c.view x U) (c.read x x) R) (hr : r ∈ R) :
    ∀ᶠ t in 𝓝[>] 0, ∀ y ∈ c.src x, c.read x y = r t → Wall c U y := by
  obtain ⟨M,hp⟩ : ∃ M : ℂ ≃L[ℝ] ℂ, 0 < (M (deriv r 0)).re := by
    obtain ⟨L,m⟩ := h.transverse
    rcases lt_or_gt_of_ne (m r hr) with n|p
    · exact ⟨L.trans (.neg ℝ), neg_pos.mpr n⟩
    · exact ⟨L,p⟩
  obtain ⟨f,g⟩ := h.curve hr hp
  let k w := (M w).im - f (M w).re
  have cut : ∀ᶠ s in 𝓝[>] (M (c.read x x)).re,
      ∀ w, (M w).re = s → w ∈ c.view x U → k w ≠ 0 := by
    obtain ⟨u,tu,eu⟩ := g.reach
    filter_upwards [eu, tu.eventually (h.cut hr)]
    rintro s eq sm w rfl hm zero
    have : r (u (M w).re) = w :=
      M.injective (eq.trans (Complex.ext rfl (sub_eq_zero.mp zero).symm))
    exact sm (by rwa [this])
  have d := h.deriv_real M hr
  have tu : Tendsto (fun t => (M (r t)).re) (𝓝[>] 0) (𝓝[>] (M (c.read x x)).re) := by
    rw [← h.base hr]
    exact tendsto_nhdsWithin_iff.mpr ⟨d.continuousAt.continuousWithinAt,
      right_of_pos d.hasDerivWithinAt hp⟩
  replace cut : ∀ᶠ s in 𝓝[>] (M (c.read x x)).re, ∀ᶠ q in 𝓝 s,
      ∀ w, (M w).re = q → w ∈ c.view x U → k w ≠ 0 :=
    (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr cut
  filter_upwards [nhdsWithin_le_nhds g.on, tu.eventually (nhdsWithin_le_nhds g.smooth),
    tu.eventually cut] with t e sm near y hy ey
  refine ⟨x, hy, k, ?_⟩
  rw [ey]
  refine ⟨(Complex.imCLM.contDiff.comp M.contDiff).contDiffAt.sub
    (sm.comp (r t) (f := Complex.reCLM ∘ M) (Complex.reCLM.contDiff.comp M.contDiff).contDiffAt), sub_eq_zero.mpr e,
    graph_diff _ (sm.differentiableAt (by simp)), ?_⟩
  filter_upwards [((Complex.continuous_re.comp M.continuous).tendsto (r t)).eventually near]
    with w hw using hw w rfl

section Wall

variable [T2Space S]

lemma Cutting.finite_no_wall (h : Cutting c U) :
    {x | x ∈ frontier U ∧ ¬ Wall c U x}.Finite := by
  have k := h.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have near (x : S) (hx : x ∈ frontier U) :
      ∀ᶠ y in 𝓝[frontier U] x, Wall c U y ∨ y = x := by
    obtain ⟨R,w⟩ := h.walls x hx
    have star := Walls.starry h w
    have all : ∀ᶠ t in 𝓝[>] 0, ∀ r ∈ R, ∀ y ∈ c.src x, c.read x y = r t → Wall c U y :=
      (eventually_all_finite w.finite).mpr fun _ hr => arc_wall star hr
    obtain ⟨ε,hε,g⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp all
    filter_upwards [w.cover ε hε, nhdsWithin_le_nhds ((c.source x).mem_nhds (c.center x))]
    rintro y ⟨r,hr,t,ht,e⟩ hy
    rcases ht.1.eq_or_lt with rfl|pos
    · exact .inr (c.inj x hy (c.center x) (e.symm.trans (w.base hr)))
    exact .inl (g ⟨pos,ht.2⟩ r hr y hy e.symm)
  obtain ⟨t, -, sub⟩ := k.elim_nhdsWithin_subcover _ near
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨y,hy,hor⟩ := mem_iUnion₂.mp (sub hx.1)
  rwa [hor.resolve_left hx.2]

lemma Piece.in_frontier (h : Piece U π) {t} (ht : π t ∉ U) :
    π t ∈ frontier U :=
  ⟨h.range_eq ▸ mem_range_self _, fun ht' => ht (interior_subset ht')⟩

lemma Piece.map_nhds (h : Piece U π) (hc : Cutting c U) {t a} (ht : π t ∈ U)
    (ha : π t ∈ c.src a) :
    map (c.read a ∘ π) (𝓝 t) = 𝓝 (c.read a (π t)) := by
  have mm : map π (𝓝 t) = 𝓝[U] (π t) := by
    rw [nhdsWithin_eq_nhds.mpr (hc.open_U.mem_nhds ht)]
    refine le_antisymm h.continuous.continuousAt ?_
    apply le_trans _ (map_mono (h.splitOver.core_nhds ht))
    exact (map_comap_of_mem (mem_of_superset (hc.open_U.mem_nhds ht)
      (fun x hx => (h.unique x hx).exists))).ge
  rw [← map_map, mm, c.map ha,
    nhdsWithin_eq_nhds.mpr ((hc.view a).mem_nhds (mem_image_of_mem _ ⟨ha,ht⟩))]

lemma punctured_neighborhood {V : Set ℂ} {z} (h : V ∈ 𝓝 z) :
    ∃ D ∈ 𝓝[≠] z, D ⊆ V ∩ {z}ᶜ ∧ IsConnected D := by
  obtain ⟨W,m,s,_,p⟩ := Analytic.exists_good_disk
    (by simp [Analytic.cdim_model]) h (t := {z}ᶜ) (by simp)
  exact ⟨_, inter_mem (nhdsWithin_le_nhds m) self_mem_nhdsWithin,
    inter_subset_inter_left _ s, p.isConnected⟩

/-- The border has no isolated points, even on a split branch. -/
lemma Piece.no_isolated (h : Piece U π) (hc : Cutting c U) {t} (ht : π t ∉ U) :
    ∃ᶠ y in 𝓝 t, π y ∉ U ∧ y ≠ t := by
  have := h.compact
  have := h.hausdorff
  by_contra n
  let x := π t
  let f := c.read x ∘ π
  obtain ⟨K,km,kc,ks⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem ((h.continuous.tendsto t) ((c.source x).mem_nhds (c.center x)))
      (not_frequently.mp n))
  have ti := mem_interior_iff_mem_nhds.mpr km
  have regular {y} (hy : y ∈ K) (ne : y ≠ t) : π y ∈ U :=
    Classical.byContradiction fun a => (ks hy).2 ⟨a,ne⟩
  have ct {y} (hy : y ∈ K) : ContinuousAt f y :=
    (c.continuousAt (ks hy).1).comp h.continuous.continuousAt
  have cf : ContinuousOn f K := fun _ hy => (ct hy).continuousWithinAt
  let A := f '' (interior K ∩ π ⁻¹' U)
  have op : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨y,hy,rfl⟩
    change A ∈ 𝓝 (c.read x (π y))
    rw [← h.map_nhds hc hy.2 (ks (interior_subset hy.1)).1]
    exact image_mem_map ((isOpen_interior.inter (hc.open_U.preimage h.continuous)).mem_nhds hy)
  have sub : A ⊆ c.view x U := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_, ⟨(ks (interior_subset hy.1)).1, hy.2⟩, rfl⟩
  have notin : f t ∉ A := by
    rintro hy
    obtain ⟨y,h₁,e⟩ := sub hy
    exact ht (show x ∈ U from (c.inj x h₁.1 (c.center x) e) ▸ h₁.2)
  have closed := ((kc.sdiff (isOpen_interior (s := K))).isCompact.image_of_continuousOn
    (cf.mono sdiff_subset)).isClosed
  obtain ⟨D,m,s,pre⟩ := punctured_neighborhood (z := f t)
    (closed.isOpen_compl.mem_nhds (by
      rintro ⟨y,hy,e⟩
      exact ht (show x ∈ U from (c.inj x (ks hy.1).1 (c.center x) e) ▸
        regular hy.1 (by rintro rfl; exact hy.2 ti))))
  have meet : (D ∩ A).Nonempty := by
    obtain ⟨N,nm,sN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp m
    obtain ⟨y,yu,yi,yn⟩ :=
      ((mem_closure_iff_frequently.mp (h.dense t)).and_eventually
        ((isOpen_interior.eventually_mem ti).and
          ((ct (interior_subset ti)).tendsto.eventually (eventually_mem_set.mpr nm)))).exists
    have ya : f y ∈ A := ⟨_,⟨yi,yu⟩,rfl⟩
    exact ⟨_,sN ⟨yn,fun e => notin ((show f y = f t from e) ▸ ya)⟩,ya⟩
  have cover : D ⊆ A := by
    refine pre.isPreconnected.subset_of_closure_inter_subset op meet ?_
    rintro z ⟨zc,zd⟩
    obtain ⟨y,hy,rfl⟩ := closure_minimal
      (image_mono (inter_subset_left.trans interior_subset))
      (kc.isCompact.image_of_continuousOn cf).isClosed zc
    have yi : y ∈ interior K := by
      by_contra a
      exact (s zd).1 ⟨_,⟨hy,a⟩,rfl⟩
    exact ⟨_, ⟨yi, regular hy (fun e => (s zd).2 (congrArg f e))⟩, rfl⟩
  obtain ⟨R,w⟩ := hc.walls x (h.in_frontier ht)
  obtain ⟨r,hr⟩ := w.nonempty
  have tend : Tendsto r (𝓝[>] 0) (𝓝[≠] (f t)) := by
    rw [show f t = r 0 from (w.base hr).symm]
    exact (((w.smooth hr).self_of_nhds.differentiableAt (by simp)).hasDerivAt.tendsto_nhdsNE
      (w.regular hr)).mono_left (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  obtain ⟨_,rn,rd⟩ := ((w.cut hr).and (tend.eventually (eventually_mem_set.mpr m))).exists
  exact rn (sub (cover rd))

end Wall

/-! A ray pointing to the left of an oriented edge enters the tile interior. -/

local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioo (0:ℝ) 1

def blade (v : ℂ) : ℂ →L[ℝ] ℝ :=
  v.re • Complex.imCLM - v.im • Complex.reCLM

lemma blade_nonzero {v} (hv : v ≠ 0) : blade v ≠ 0 := by
  intro e
  have r := DFunLike.congr_fun e Complex.I
  have i := DFunLike.congr_fun e 1
  simp [blade] at r i
  exact hv (Complex.ext r i)

lemma blade_det (u : Fin 2 → ℂ) :
    Complex.basisOneI.det u = blade (u 0) (u 1) := by
  simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply, blade, mul_comm]

lemma blade_map (L : ℂ →L[ℝ] ℂ) (v w) :
    blade (L v) (L w) = L.det * blade v w := by
  have h := Complex.basisOneI.det_comp L.toLinearMap ![v,w]
  rw [blade_det, blade_det] at h
  exact h

lemma blade_smul (a : ℝ) (v w) : blade (a • v) w = a * blade v w := by
  simp [blade]
  ring

def spur (j : Fin 3) := corner (j+1) - corner j

lemma spur_ne (j) : spur j ≠ 0 :=
  sub_ne_zero.mpr (fun e => by simpa using corner_injective e)

lemma edge_smooth (j) : ContDiff ℝ ∞ (edge j) := by unfold edge; fun_prop

lemma edge_deriv (j s) : HasDerivAt (edge j) (spur j) s := by
  rw [spur, sub_eq_add_neg, add_comm]
  simpa only [neg_smul, one_smul] using!
    ((((hasDerivAt_id' s).const_sub 1).smul_const (corner j)).add
      ((hasDerivAt_id' s).smul_const (corner (j+1))))

lemma third_gain (z z' : ℂ) (j : Fin 3) :
    wt z' (j+2) = wt z (j+2) + (blade (spur j) z' - blade (spur j) z) := by
  fin_cases j <;> dsimp [spur, corner, wt] <;> simp [blade]
  ring

lemma flank {j : Fin 3} {s : ℝ} (hs : s ∈ J) {x : ℝ → ℂ} {v : ℂ}
    (d : HasDerivAt x v 0) (e : x 0 = edge j s) (b : 0 < blade (spur j) v) :
    ∀ᶠ t in 𝓝[>] 0, x t ∈ interior patch := by
  have persists (k) (h : 0 < wt (edge j s) k) :
      ∀ᶠ t in 𝓝[>] 0, 0 < wt (x t) k :=
    ((continuous_wt k).continuousAt.comp d.continuousAt).continuousWithinAt
      (Ioi_mem_nhds (by simpa [e]))
  have d' := (blade (spur j)).hasFDerivAt.comp_hasDerivAt 0 d
  filter_upwards [persists j (by rw [wt_edge_first]; exact sub_pos.mpr hs.2),
    persists (j+1) (by rw [wt_edge_second]; exact hs.1),
    right_of_pos d'.hasDerivWithinAt b] with t h₁ h₂ h₃
  refine mem_interior_patch_iff.mpr fun k => ?_
  rcases trichotomy3 j k with h|h|h <;> rw [h]
  · exact h₁
  · exact h₂
  · rw [third_gain (edge j s), wt_edge_third, zero_add, ← e]
    exact sub_pos.mpr h₃

def beam (z w : ℂ) (t : ℝ) := z + t • w

lemma beam_zero (z w) : beam z w 0 = z := by simp [beam]

lemma beam_deriv (z w) : HasDerivAt (beam z w) w 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z)

lemma Signed.left {g : ℂ → ℂ} {s} (j : Fin 3) (hs : s ∈ J)
    (r : Signed 1 g (edge j s)) {w} (hw : 0 < blade (fderiv ℝ g (edge j s) (spur j)) w) :
    ∃ x : ℝ → ℂ, x 0 = edge j s ∧ Tendsto x (𝓝[>] 0) (𝓝[interior patch] (edge j s)) ∧
      g ∘ x =ᶠ[𝓝 (0:ℝ)] beam (g (edge j s)) w := by
  obtain ⟨e,rfl,es⟩ := r.chart
  let b := beam (e (edge j s)) w
  let x := e.symm ∘ b
  have ez : b 0 = _ := beam_zero ..
  have et : b 0 ∈ e.target := ez ▸ e.map_source es
  have x₀ : e.symm (b 0) = edge j s := by rw [ez, e.left_inv es]
  have r' := Signed.symm et (x₀ ▸ r)
  have db : HasDerivAt b w 0 := beam_deriv ..
  have dx : HasDerivAt x _ _ := r'.diff.hasFDerivAt.comp_hasDerivAt 0 db
  have eq : e ∘ x =ᶠ[𝓝 0] b :=
    db.continuousAt.eventually (e.eventually_right_inverse et)
  refine ⟨x, x₀, tendsto_nhdsWithin_iff.mpr ⟨?_, flank hs dx x₀ ?_⟩, eq⟩
  · exact (show x 0 = _ from x₀) ▸ dx.continuousAt.continuousWithinAt
  change x 0 = _ at x₀
  have dd := (show DifferentiableAt ℝ e (x 0) from x₀ ▸ r.diff).hasFDerivAt.comp_hasDerivAt 0 dx
  have img := dd.unique (db.congr_of_eventuallyEq eq)
  rw [show x 0 = _ from x₀] at img
  have dpos := r.pos
  rw [one_mul] at dpos
  rw [← img, blade_map] at hw
  exact pos_of_mul_pos_right hw dpos.le

variable {ι : Type}

/-- Perfected weak tiling before matching: marked, regular and oriented,
including all exceptional frontier points among the marks. -/
structure Parade (c : Coordinates S) (U : Set S) (π : T → S)
    (A : Set T) (t : ι → ℂ → T) : Prop extends Tiling (SmoothFaceParam c π A) (π ⁻¹' U) t where
  cut : Cutting c U
  piece : Piece U π
  finite : A.Finite
  walls (x) : x ∉ A → π x ∉ U → Wall c U (π x)

lemma Piece.parade [T2Space S] (h : Piece U π) (hc : Cutting c U) :
    ∃ A₀ : Set T, A₀.Finite ∧ ∀ A, A₀ ⊆ A → A.Finite →
      ∃ (ι : Type) (_ : Finite ι) (t : ι → ℂ → T), Parade c U π A t := by
  obtain ⟨A₀,finite,h₀⟩ := h.gilded hc
  have f : (π ⁻¹' {x | x ∈ frontier U ∧ ¬ Wall c U x}).Finite :=
    hc.finite_no_wall.preimage' (fun x _ => h.finite x)
  refine ⟨_, finite.union f, fun A sub fA => ?_⟩
  obtain ⟨_, fi, t, ht⟩ := h₀ A (subset_union_left.trans sub) fA
  exact ⟨_, fi, t, ht, hc, h, fA, fun x hx hu => Classical.byContradiction
    fun n => hx (sub (.inr ⟨h.in_frontier hu, n⟩))⟩

def stroke (t : ι → ℂ → T) (e : Edge ι) := t e.1 ∘ edge e.2

def tangent (c : Coordinates S) (π : T → S) (t : ι → ℂ → T) (a : S)
    (e : Edge ι) (s : ℝ) :=
  derivWithin (c.read a ∘ π ∘ stroke t e) I s

namespace Parade

variable {A : Set T} {t : ι → ℂ → T}
  {a : S} {e f : Edge ι} {s r : ℝ}

lemma inj (h : Parade c U π A t) (i) : InjOn (t i) patch :=
  (h.good i).block.inj

lemma stroke_inj (h : Parade c U π A t) (e) : InjOn (stroke t e) I :=
  (h.inj _).comp (edge_injective _).injOn (fun _ => edge_mem _)

lemma stroke_cont (h : Parade c U π A t) (e) : ContinuousOn (stroke t e) I :=
  (h.continuous _).comp (continuous_edge _).continuousOn (fun _ => edge_mem _)

omit [TopologicalSpace T] in
private lemma tangent_eq (hs : s ∈ I) {g}
    (hg : Signed 1 g (edge e.2 s))
    (q : c.read a ∘ π ∘ t e.1 =ᶠ[𝓝[patch] (edge e.2 s)] g) :
    tangent c π t a e s = fderiv ℝ g (edge e.2 s) (spur e.2) ∧
    ContDiffWithinAt ℝ ∞ (c.read a ∘ π ∘ stroke t e) I s := by
  have k : c.read a ∘ π ∘ stroke t e =ᶠ[𝓝[I] s] g ∘ edge e.2 :=
    q.comp_tendsto ((continuous_edge _).continuousOn _ hs |>.tendsto_nhdsWithin
      (fun _ => edge_mem _))
  have d := (hg.diff.hasFDerivAt.comp_hasDerivAt _ (edge_deriv ..)).hasDerivWithinAt
    |>.congr_of_eventuallyEq k (k.eq_of_nhdsWithin hs)
  exact ⟨d.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs),
    (hg.smooth.comp _ (edge_smooth _).contDiffAt).contDiffWithinAt.congr_of_eventuallyEq k
      (k.eq_of_nhdsWithin hs)⟩

lemma regular (h : Parade c U π A t) (hs : s ∈ I) (ha : π (stroke t e s) ∈ c.src a) :
    ContDiffWithinAt ℝ ∞ (c.read a ∘ π ∘ stroke t e) I s ∧ tangent c π t a e s ≠ 0 := by
  obtain ⟨g,r,q⟩ := (h.good e.1).model (edge_mem e.2 hs) ha
  obtain ⟨v,sm⟩ := tangent_eq hs r q
  rw [v]
  exact ⟨sm, (map_ne_zero_iff _ (Sound.bijective ⟨_, r⟩).1).mpr (spur_ne _)⟩

lemma enters (h : Parade c U π A t) (hs : s ∈ J) (ha : π (stroke t e s) ∈ c.src a)
    {w} (b : 0 < blade (tangent c π t a e s) w) :
    ∃ p : ℝ → T, p 0 = stroke t e s ∧
      Tendsto p (𝓝[>] 0) (𝓝[t e.1 '' interior patch] (stroke t e s)) ∧
      c.read a ∘ π ∘ p =ᶠ[𝓝[>] 0] beam (c.read a (π (stroke t e s))) w := by
  have hz := edge_mem e.2 (Ioo_subset_Icc_self hs)
  obtain ⟨g,r,q⟩ := (h.good e.1).model hz ha
  rw [(tangent_eq (Ioo_subset_Icc_self hs) r q).1] at b
  obtain ⟨x, x₀, tx, eq⟩ := r.left e.2 hs b
  refine ⟨t e.1 ∘ x, congrArg (t e.1) x₀, ?_, ?_⟩
  · exact (((h.continuous e.1 _ hz).mono interior_subset).tendsto_nhdsWithin_image).comp tx
  · have center : c.read a (π (stroke t e s)) = _ := q.eq_of_nhdsWithin hz
    rw [center]
    exact (q.comp_tendsto (tx.mono_right (nhdsWithin_mono _ interior_subset))).trans
      (eq.filter_mono nhdsWithin_le_nhds)

lemma edge_ne (h : Parade c U π A t) (hs : s ∈ J) (hr : r ∈ I)
    (eq : stroke t e s = stroke t f r) (ne : e ≠ f) : e.1 ≠ f.1 := by
  intro e1
  have k : edge e.2 s = edge f.2 r :=
    h.inj f.1 (edge_mem _ (Ioo_subset_Icc_self hs)) (edge_mem _ hr)
      (by nth_rw 1 [← e1]; exact eq)
  have z : f.2 + 2 = e.2 + 2 := (wt_edge_zero_iff hs).mp (k ▸ wt_edge_third ..)
  exact ne (Prod.ext e1 (add_right_cancel z.symm))

lemma blade_positive {v : ℂ} (ne : v ≠ 0) : ∃ w, 0 < blade v w := by
  by_contra! a
  have m : IsLocalMax (blade v) 0 :=
    Eventually.of_forall fun w => (a w).trans_eq (map_zero _).symm
  exact blade_nonzero ne (m.hasFDerivAt_eq_zero (blade v).hasFDerivAt)

lemma gap (h : Parade c U π A t) (hs : s ∈ J) (hr : r ∈ J)
    (eq : stroke t e s = stroke t f r) (ne : e ≠ f)
    (ha : π (stroke t e s) ∈ c.src a) {w}
    (hw : 0 < blade (tangent c π t a e s) w) :
    blade (tangent c π t a f r) w < 0 := by
  have hb := eq ▸ ha
  have excludes {v} (hv : 0 < blade (tangent c π t a e s) v) :
      blade (tangent c π t a f r) v ≤ 0 := by
    by_contra! pos
    obtain ⟨p, -, tp, bp⟩ := h.enters hs ha hv
    obtain ⟨q, -, tq, bq⟩ := h.enters hr hb pos
    rw [eq] at bp
    have o := (c.source a).preimage h.piece.continuous
    obtain ⟨u, ep, eq', i, j, ap, aq⟩ :=
      (bp.and (bq.and ((tp.eventually eventually_mem_nhdsWithin).and
        ((tq.eventually eventually_mem_nhdsWithin).and
          (((tp.mono_right nhdsWithin_le_nhds).eventually (o.eventually_mem ha)).and
           ((tq.mono_right nhdsWithin_le_nhds).eventually (o.eventually_mem hb))))))).exists
    have same : π (p u) = π (q u) := c.inj a ap aq (ep.trans eq'.symm)
    exact disjoint_left.mp (h.apart (h.edge_ne hs (Ioo_subset_Icc_self hr) eq ne)) i
      ((h.piece.unique _ ((h.maps f.1).image_subset j)).unique same rfl ▸ j)
  apply (excludes hw).lt_of_ne
  intro z
  have m : IsLocalMax (blade (tangent c π t a f r)) w :=
    ((blade _).continuous.continuousAt.eventually (eventually_gt_nhds hw)).mono
      fun v hv => (excludes hv).trans_eq z.symm
  exact blade_nonzero (h.regular (Ioo_subset_Icc_self hr) hb).2
    (m.hasFDerivAt_eq_zero (blade _).hasFDerivAt)

lemma no_third (h : Parade c U π A t) (hs : s ∈ J) (hr : r ∈ J)
    (eq : stroke t e s = stroke t f r) (ne : e ≠ f)
    {g : Edge ι} {q} (hq : q ∈ J) (eg : stroke t e s = stroke t g q) :
    e = g ∨ f = g := by
  have ha := c.center (π (stroke t e s))
  obtain ⟨w,hw⟩ := blade_positive (h.regular (Ioo_subset_Icc_self hs) ha).2
  by_contra! n
  have fneg := h.gap hs hr eq ne ha hw
  have gneg := h.gap hs hq eg n.1 ha hw
  have := h.gap hr hq (eq.symm.trans eg) n.2 (a := π (stroke t e s)) (by rwa [← eq]) (w := -w)
    (by rwa [map_neg, neg_pos])
  rw [map_neg, neg_lt_zero] at this
  exact lt_asymm this gneg

private lemma straddle {A : Set ℝ} (h : IsPreconnected A) (hz : 0 ∉ A)
    {g : ℂ → ℝ} {z} (zero : g z = 0) (d : DifferentiableAt ℝ g z) {v}
    (p : ∀ᶠ u in 𝓝[>] 0, g (beam z v u) ∈ A)
    (m : ∀ᶠ u in 𝓝[>] 0, g (beam z (-v) u) ∈ A) :
    fderiv ℝ g z v = 0 := by
  have one {w} (p : ∀ᶠ u in 𝓝[>] 0, g (beam z w u) ∈ A)
      (m : ∀ᶠ u in 𝓝[>] 0, g (beam z (-w) u) ∈ A) : ¬0 < fderiv ℝ g z w := by
    intro pos
    have hd (w) := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (beam_deriv z w) (beam_zero z w).symm
    obtain ⟨a, ha, pa⟩ := (p.and (right_of_pos (hd w).hasDerivWithinAt pos)).exists
    obtain ⟨b, hb, mb⟩ := (m.and (right_of_pos (hd (-w)).neg.hasDerivWithinAt
      (by rw [map_neg, neg_neg]; exact pos))).exists
    simp [beam_zero, zero] at pa mb
    exact hz (h.ordConnected.out hb ha ⟨mb.le, pa.le⟩)
  exact le_antisymm (not_lt.mp (one p m)) (not_lt.mp (by
    simpa using one m (by simpa using p)))

lemma start (h : Parade c U π A t) (e) : stroke t e 0 ∈ A := by
  simpa [stroke] using (h.good e.1).vertex e.2

lemma finish (h : Parade c U π A t) (e) : stroke t e 1 ∈ A := by
  simpa [stroke] using (h.good e.1).vertex (e.2+1)

lemma unmarked (h : Parade c U π A t) (hs : s ∈ J) : stroke t e s ∉ A := by
  intro hs'
  obtain ⟨j,q⟩ := (h.good e.1).hit (edge_mem e.2 (Ioo_subset_Icc_self hs)) hs'
  have eq := wt_edge_second e.2 s
  rw [← q, wt_corner] at eq
  split at eq
  exacts [hs.2.ne' eq, hs.1.ne eq]

lemma overlap_core (h : Parade c U π A t) (hs : s ∈ J) (hr : r ∈ J)
    (eq : stroke t e s = stroke t f r) (ne : e ≠ f) : π (stroke t e s) ∈ U := by
  by_contra out
  let x := stroke t e s
  obtain ⟨a,ha,g,sm,zero,nz,no⟩ := h.walls _ (h.unmarked hs) out
  let u := c.read a ∘ π
  have near : ∀ᶠ y in 𝓝 x, ContinuousAt (g ∘ u) y ∧
      (π y ∈ U → g (u y) ≠ 0) := by
    have ct {y} (hy : π y ∈ c.src a) : ContinuousAt u y :=
      (c.continuousAt hy).comp h.piece.continuous.continuousAt
    filter_upwards [((c.source a).preimage h.piece.continuous).eventually_mem ha,
      (ct ha).eventually no,
      (ct ha).eventually ((sm.of_le (m := 0) (by simp)).eventually (by simp))] with y hy av sy
    exact ⟨sy.continuousAt.comp (ct hy), fun yu => av ⟨_, ⟨hy,yu⟩, rfl⟩⟩
  obtain ⟨B,bm,bs,bc⟩ := h.piece.normal x _ near
  let R := (g ∘ u) '' B
  have con : IsPreconnected R := bc.image _ (fun _ hy => (bs hy).1.1.continuousWithinAt)
  have zr : 0 ∉ R := by
    rintro ⟨y,hy,ey⟩
    exact (bs hy).1.2 (bs hy).2 ey
  have inR {k q w} (hq : q ∈ J) (ex : stroke t k q = stroke t e s)
      (hw : 0 < blade (tangent c π t a k q) w) :
      ∀ᶠ l in 𝓝[>] 0, g (beam (u x) w l) ∈ R := by
    obtain ⟨p, _, tp, bp⟩ := h.enters hq (ex ▸ ha) hw
    rw [ex] at tp bp
    filter_upwards [bp, tp.eventually (eventually_mem_set.mpr
      ((nhdsWithin_mono _ (h.maps k.1).image_subset) bm))] with l hl pl
    exact ⟨_, pl, congrArg g hl⟩
  have vanish {w} (hw : 0 < blade (tangent c π t a e s) w) :
      fderiv ℝ g (u x) w = 0 :=
    straddle con zr zero (sm.differentiableAt (by simp))
      (inR hs rfl hw)
      (inR hr eq.symm (by rw [map_neg, neg_pos]; exact h.gap hs hr eq ne ha hw))
  obtain ⟨w,hw⟩ := blade_positive (h.regular (Ioo_subset_Icc_self hs) ha).2
  have m : IsLocalMax (fderiv ℝ g (u x)) w :=
    ((blade _).continuous.continuousAt.eventually (eventually_gt_nhds hw)).mono
      fun _ hv => (vanish hv).trans_le (vanish hw).ge
  exact nz (m.hasFDerivAt_eq_zero (fderiv ℝ g (u x)).hasFDerivAt)

variable {i j : ι} {z w : ℂ}

/-- Recognize face membership in straightened local coordinates. -/
private lemma local_face [T2Space S] (h : Parade c U π A t) (hz : z ∈ patch)
    (hu : π (t i z) ∈ U) :
    ∃ u : T → ℂ, map u (𝓝 (t i z)) = 𝓝 z ∧
      ∀ᶠ y in 𝓝 (t i z),
        (y ∈ t i '' patch → u y ∈ patch) ∧
        (u y ∈ interior patch → y ∈ t i '' interior patch) := by
  have := h.piece.hausdorff
  let a := π (t i z)
  let g := c.read a ∘ π
  obtain ⟨f,r,q⟩ := (h.good i).model hz (c.center a)
  change g ∘ t i =ᶠ[_] _ at q
  obtain ⟨k,rfl,ks⟩ := r.chart
  let u := k.symm ∘ g
  have eq : g (t i z) = k z := q.eq_of_nhdsWithin hz
  have mg := h.piece.map_nhds h.cut hu (c.center a)
  change map g (𝓝 (t i z)) = 𝓝 (g (t i z)) at mg
  rw [eq] at mg
  have mu : map u (𝓝 (t i z)) = 𝓝 z := by
    rw [← map_map, mg, k.symm.map_nhds_eq (k.map_source ks), k.left_inv ks]
  refine ⟨u,mu, ?_⟩
  have chart := ((c.source a).preimage h.piece.continuous).eventually_mem (c.center a)
    (x := t i z)
  obtain ⟨V,good,o,zV⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (q.and
    (((k.eventually_left_inverse ks).filter_mono nhdsWithin_le_nhds).and
      ((h.continuous i z hz).eventually chart))))
  have away := ((isCompact_patch.inter_right o.isClosed_compl).image_of_continuousOn
    ((h.continuous i).mono sdiff_subset)).isClosed.isOpen_compl
  have here : t i z ∉ t i '' (patch \ V) := by
    rintro ⟨w,hw,e⟩
    exact hw.2 ((h.inj i hw.1 hz e) ▸ zV)
  filter_upwards [away.eventually_mem here, mu.le (o.mem_nhds zV),
    chart, mg.le (k.eventually_right_inverse (k.map_source ks))]
    with y hy (yv : u y ∈ V) ya yk
  constructor
  · rintro ⟨w,hw,rfl⟩
    have wv : w ∈ V := by
      by_contra n
      exact hy ⟨_, ⟨hw,n⟩, rfl⟩
    obtain ⟨q',l,_⟩ := good w wv hw
    rwa [show u (t i w) = w from (congrArg k.symm q').trans l]
  · intro yi
    obtain ⟨q',_,wa⟩ := good _ yv (interior_subset yi)
    have same := c.inj a wa ya (q'.trans yk)
    exact ⟨_, yi, (h.piece.unique _ (h.maps i yi)).unique rfl same.symm⟩

lemma interior_open [T2Space S] (h : Parade c U π A t) (i) :
    IsOpen (t i '' interior patch) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨u,mu,p⟩ := h.local_face (interior_subset hz) (h.maps i hz)
  filter_upwards [p, mu.le (isOpen_interior.mem_nhds hz)] with y hy yu using hy.2 yu

lemma boundary [T2Space S] (h : Parade c U π A t) (hw : w ∈ patch)
    (eq : t i z = t j w) (ne : i ≠ j) : z ∉ interior patch := by
  intro zi
  have o := h.interior_open i
  have wm : t j w ∈ closure (t j '' interior patch) :=
    (mapsTo_image (t j) (interior patch)).closure_of_continuousOn
      (by rw [closure_interior_patch]; exact h.continuous j)
      (by rwa [closure_interior_patch])
  obtain ⟨_,y,z'⟩ := mem_closure_iff.mp wm _ o ⟨z,zi,eq⟩
  exact disjoint_left.mp (h.apart ne) y z'

lemma must_open (h : Parade c U π A t) (hs : s ∈ I)
    (n : stroke t e s ∉ A) : s ∈ J :=
  ⟨hs.1.lt_of_ne (by rintro rfl; exact n (h.start e)),
    hs.2.lt_of_ne (by rintro rfl; exact n (h.finish e))⟩

lemma covered [Finite ι] (h : Parade c U π A t) (x) : ∃ i, x ∈ t i '' patch := by
  have := h.piece.hausdorff
  exact h.toTiling.closed_cover (h.piece.dense x)

lemma vertices [Finite ι] (h : Parade c U π A t) {x} (hx : x ∈ A) :
    ∃ i j, t i (corner j) = x := by
  obtain ⟨i,z,hz,rfl⟩ := h.covered x
  obtain ⟨j,rfl⟩ := (h.good i).hit hz hx
  exact ⟨i,j,rfl⟩

private lemma closed_near {K : Type} [Finite K] {F : K → Set T}
    (cl : ∀ k, IsClosed (F k)) (x : T) :
    ∀ᶠ y in 𝓝 x, ∀ k, y ∈ F k → x ∈ F k := by
  refine eventually_all.mpr fun k => ?_
  by_cases m : x ∈ F k
  · exact Eventually.of_forall fun _ _ => m
  · exact ((cl k).isOpen_compl.eventually_mem m).mono fun _ n h => (n h).elim

lemma core_overlap [T2Space S] [Finite ι] (h : Parade c U π A t) (hs : s ∈ J)
    (hu : π (stroke t e s) ∈ U) :
    ∃ f ≠ e, stroke t e s ∈ stroke t f '' J := by
  have := h.piece.hausdorff
  have hz := edge_mem e.2 (Ioo_subset_Icc_self hs)
  obtain ⟨u,mu,p⟩ := h.local_face hz hu
  have exists_other : ∃ i ≠ e.1, stroke t e s ∈ t i '' patch := by
    by_contra! n
    apply edge_notMem_interior e.2 s
    rw [mem_interior_iff_mem_nhds, ← mu, mem_map]
    filter_upwards [p, closed_near (fun i =>
      (isCompact_patch.image_of_continuousOn (h.continuous i)).isClosed) _] with y py same
    obtain ⟨i,yi⟩ := h.covered y
    have : i = e.1 := by
      by_contra ne
      exact n i ne (same i yi)
    exact py.1 (this ▸ yi)
  obtain ⟨i,ne,w,hw,eq⟩ := exists_other
  obtain ⟨j,r,hr,rfl⟩ := exists_edge hw (h.boundary hz eq ne)
  change stroke t (i,j) r = _ at eq
  exact ⟨⟨i,j⟩, fun e => ne (congrArg Prod.fst e),
    r, h.must_open (e := (i,j)) hr (eq ▸ h.unmarked hs), eq⟩

lemma stroke_open_image (h : Parade c U π A t) (e) :
    stroke t e '' J = stroke t e '' I \ A :=
  Set.ext fun _ => ⟨by
    rintro ⟨s,hs,rfl⟩
    exact ⟨⟨_, Ioo_subset_Icc_self hs, rfl⟩, h.unmarked hs⟩, by
    rintro ⟨⟨s,hs,rfl⟩,n⟩
    exact ⟨s, h.must_open hs n, rfl⟩⟩

lemma stroke_closed (h : Parade c U π A t) (e) : IsClosed (stroke t e '' I) := by
  have := h.piece.hausdorff
  exact (isCompact_Icc.image_of_continuousOn (h.stroke_cont e)).isClosed

lemma stroke_closure (h : Parade c U π A t) (e) :
    closure (stroke t e '' J) = stroke t e '' I := by
  refine Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) (h.stroke_closed e))
    ?_
  have := (mapsTo_image (stroke t e) J).closure_of_continuousOn
    (by rw [closure_Ioo zero_ne_one]; exact h.stroke_cont e)
  rw [closure_Ioo zero_ne_one] at this
  exact this.image_subset

end Parade

/-- Picking the member in a finite closed cover on a connected set.
Related: OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet.Lens (`flood`, quantitative and more general).
Here we need just Mathlib disjoint-family. -/
lemma pickPart {D : Set T} (hd : IsConnected D)
    {κ : Type} [Finite κ] {F : κ → Set T} (cl : ∀ k, IsClosed (F k))
    (cov : ∀ x ∈ D, ∃ k, x ∈ F k)
    (uniq : ∀ x ∈ D, ∀ k l, x ∈ F k → x ∈ F l → k = l) :
    ∃ k, ∀ x ∈ D, ∀ l, x ∈ F l ↔ l = k := by
  obtain ⟨x,hx⟩ := hd.nonempty
  obtain ⟨k,hk⟩ := cov x hx
  let W l := ((↑) : D → T) ⁻¹' F l
  let live := {l | (W l).Nonempty}
  have := isConnected_iff_connectedSpace.mp hd
  have : Subsingleton live := by
    refine subsingleton_of_disjoint_isClosed_iUnion_eq_univ (s := fun i : live => W i)
      (fun i => i.property) ?_ (fun i => (cl i).preimage continuous_subtype_val) ?_
    · exact fun i j ne => disjoint_left.mpr fun {y} a b =>
        ne (Subtype.ext (uniq _ y.property i j a b))
    · refine eq_univ_of_forall fun y => ?_
      obtain ⟨i,hi⟩ := cov _ y.property
      exact mem_iUnion.mpr ⟨⟨i,y,hi⟩,hi⟩
  refine ⟨k, fun y hy l => ?_⟩
  have pin (i) (hi : y ∈ F i) : i = k :=
    congrArg Subtype.val (Subsingleton.elim
      (⟨i,⟨y,hy⟩,hi⟩ : live) ⟨k,⟨x,hx⟩,hk⟩)
  obtain ⟨i,hi⟩ := cov _ hy
  exact ⟨pin l, fun e => (show l = i from e.trans (pin i hi).symm) ▸ hi⟩

/-- The incidences as a mesh. Edges mate geometrically, with parameters
not yet matched. -/
structure Bindings (c : Coordinates S) (U : Set S) (π : T → S)
    (A : Set T) (t : ι → ℂ → T) (M : Mesh ι) : Prop extends Parade c U π A t where
  positive (i) : M.neg i = false
  rim_eq (e) : e ∈ M.rim ↔ M.twin e = e
  lip (e) (x) : x ∈ stroke t e '' J → (π x ∉ U ↔ e ∈ M.rim)
  link {e f : Edge ι} (ne : e ≠ f) (x) : x ∈ stroke t e '' J →
    (x ∈ stroke t f '' J ↔ f = M.twin e)

variable {A : Set T} {t : ι → ℂ → T}

lemma Parade.bindings [T2Space S] [Finite ι] (h : Parade c U π A t) :
    ∃ M, Bindings c U π A t M := by
  classical
  let O e := stroke t e '' J
  have conn (e) : IsConnected (O e) :=
    (isConnected_Ioo zero_lt_one).image _ ((h.stroke_cont e).mono Ioo_subset_Icc_self)
  let F e f := if e = f then (π ⁻¹' U)ᶜ else stroke t f '' I
  have cl e f : IsClosed (F e f) := by
    unfold F
    split
    exacts [(h.cut.open_U.preimage h.piece.continuous).isClosed_compl, h.stroke_closed f]
  have diag {e x} : x ∈ F e e ↔ π x ∉ U := by simp [F]
  have off {e f x} (ne : e ≠ f) (hx : x ∈ O e) : x ∈ F e f ↔ x ∈ O f := by
    unfold O at *
    rw [h.stroke_open_image] at hx ⊢
    rw [show F e f = _ from ite_eq_right ne]
    exact ⟨fun a => ⟨a,hx.2⟩, And.left⟩
  have cov e : ∀ x ∈ O e, ∃ f, x ∈ F e f := by
    rintro _ ⟨s,hs,rfl⟩
    by_cases u : π (stroke t e s) ∈ U
    · obtain ⟨f,n,hf⟩ := h.core_overlap hs u
      exact ⟨f,(off (Ne.symm n) ⟨_,hs,rfl⟩).mpr hf⟩
    · exact ⟨e, diag.mpr u⟩
  have core {e f x} (hx : x ∈ O e) (hf : x ∈ F e f) :
      π x ∉ U ↔ e = f := by
    refine ⟨fun out => ?_, by rintro rfl; exact diag.mp hf⟩
    by_contra ne
    obtain ⟨r,hr,eq⟩ := (off ne hx).mp hf
    obtain ⟨s,hs,rfl⟩ := hx
    exact out (h.overlap_core hs hr eq.symm ne)
  have uniq (e x) (hx : x ∈ O e) (f g) (hf : x ∈ F e f) (hg : x ∈ F e g) : f = g := by
    by_cases nf : e = f
    · exact nf.symm.trans ((core hx hg).mp ((core hx hf).mpr nf))
    have ng := mt (core hx hg).mpr (mt (core hx hf).mp nf)
    obtain ⟨r,hr,eq⟩ := (off nf hx).mp hf
    obtain ⟨q,hq,eg⟩ := (off ng hx).mp hg
    obtain ⟨s,hs,rfl⟩ := hx
    exact (h.no_third hs hr eq.symm nf hq eg.symm).resolve_left ng
  choose twin p using fun e => pickPart (conn e) (cl e) (cov e) (uniq e)
  have inv : Function.Involutive twin := by
    intro e
    by_cases n : e = twin e
    · rw [← n, ← n]
    obtain ⟨x,hx⟩ := (conn e).nonempty
    have hf := (off n hx).mp ((p e x hx _).mpr rfl)
    exact ((p _ x hf e).mp ((off (Ne.symm n) hf).mpr hx)).symm
  refine ⟨⟨fun _ => false, twin, {e | twin e = e}, inv, fun _ fixed => fixed⟩,
    h, fun _ => rfl, fun _ => Iff.rfl, fun e x hx => ?_, fun ne x hx => ?_⟩
  · exact diag.symm.trans ((p e x hx e).trans eq_comm)
  · exact (off ne hx).symm.trans (p _ _ hx _)

namespace Bindings

variable {M : Mesh ι}

lemma stroke_twin (h : Bindings c U π A t M) (e) :
    stroke t (M.twin e) '' J = stroke t e '' J := by
  have sub (e) : stroke t e '' J ⊆ stroke t (M.twin e) '' J := by
    by_cases n : e = M.twin e
    · rw [← n]
    exact fun x hx => (h.link n x hx).mpr rfl
  exact Subset.antisymm (by simpa [M.invol e] using sub (M.twin e)) (sub e)

lemma stroke_twin_closed (h : Bindings c U π A t M) (e) :
    stroke t (M.twin e) '' I = stroke t e '' I := by
  rw [← h.stroke_closure, ← h.stroke_closure, h.stroke_twin]

lemma rim_through [Finite ι] (h : Bindings c U π A t M) {x} (out : π x ∉ U)
    (n : x ∉ A) : ∃ e ∈ M.rim, x ∈ stroke t e '' J := by
  obtain ⟨i,z,hz,rfl⟩ := h.covered x
  obtain ⟨j,s,hs,rfl⟩ := exists_edge hz (fun zi => out (h.maps i zi))
  have m : t i (edge j s) ∈ stroke t (i,j) '' J :=
    ⟨s, h.must_open (e := (i,j)) hs n,rfl⟩
  exact ⟨_, (h.lip _ _ m).mp out, m⟩

lemma border [T2Space S] [Finite ι] (h : Bindings c U π A t M) (x) :
    π x ∉ U ↔ ∃ e ∈ M.rim, x ∈ stroke t e '' I := by
  have := h.piece.hausdorff
  constructor
  · intro out
    let B := ⋃ e ∈ M.rim, stroke t e '' I
    suffices x ∈ B from mem_iUnion₂.mp this |>.imp (fun _ ⟨a,b⟩ => ⟨a,b⟩)
    have cl : IsClosed B := Set.Finite.isClosed_biUnion (toFinite M.rim) (fun e _ => h.stroke_closed e)
    have avoid := (h.finite.sdiff (t := {x})).isClosed.isOpen_compl.eventually_mem (x := x)
      (by simp)
    apply cl.mem_of_frequently_of_tendsto _ tendsto_id
    refine ((h.piece.no_isolated h.cut out).and_eventually avoid).mono ?_
    rintro y ⟨⟨yo,n⟩,a⟩
    obtain ⟨e,er,m⟩ := h.rim_through yo (fun ya => a ⟨ya,n⟩)
    exact mem_iUnion₂.mpr ⟨e,er,image_mono Ioo_subset_Icc_self m⟩
  · rintro ⟨e,er,m⟩
    have sub : stroke t e '' J ⊆ (π ⁻¹' U)ᶜ := fun _ y => (h.lip _ _ y).mpr er
    rw [← h.stroke_closure] at m
    exact closure_minimal sub (h.cut.open_U.preimage h.piece.continuous).isClosed_compl m

end Bindings

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
