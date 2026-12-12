module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SmallDisplacements
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LipschitzDistance
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area

/-!
# Tracking short movers on the thin part

Toward *Arithmetic estimates*: compactification and exact cusps of a finite-area surface.
We show a finite list of nontrivial deck transformations suffices to
locate the ends, and obtain horodisk parametrizations.

Idea: consider a shortest representative z of a point far out,
sufficiently far to be in the thin part of very small aperture.
Choose d a deck transformation minimizing displacement at z (nontrivial).
By rigidity it also minimizes displacement everywhere d has small displacement.
Going from z back towards base, this prevents d's displacement
from growing beyond 'small' while still in that thin part. Thus sphere
control, hence only finitely many possible d. If this d occurs arbitrarily
far out then it has arbitrarily small displacement, turns out to be parabolic,
and gives a precise cusp parametrization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.ThinGeometry

open Topology Set Filter UpperHalfPlane Metric MeasureTheory
open scoped MatrixGroups

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
variable [Hull] [Keel]
variable {p : ℍ → S} {g : ConformalMetric S} {z : ℍ}

private def wake (d : deck p) (x : ℍ) : ℝ :=
  dist (d.val x) x

variable (hp : Model .hyp p)
include hp

omit [Keel] in
private lemma reg : Reg p := Hull.model_reg hp

omit [Keel] in
private lemma finite (z : ℍ) (r : ℝ) : {d : deck p | wake d z ≤ r}.Finite := by
  have hd : IsDiscrete (p ⁻¹' {p z}) :=
    isDiscrete_iff_discreteTopology.mpr (hp.cover _).discreteTopology_fiber
  have hk : (closedBall z r ∩ p ⁻¹' {p z}).Finite :=
    ((isCompact_closedBall z r).inter_right
      (isClosed_singleton.preimage hp.cover.continuous)).finite
      (hd.mono inter_subset_right)
  refine Set.Finite.of_injOn (f := fun d => d.val z) ?_ ?_ hk
  · exact fun d h => ⟨h, deck_act d z⟩
  · exact fun _ _ _ _ e => Hull.deck_ext (reg hp) e

private lemma mover {d : deck p} (hne : d ≠ 1) : ShortDisplacements.DeckIsometry p d.val :=
  ⟨Hull.deck_hol hp.hol hp.cover d, Keel.deck_iso hp d, deck_act d,
    fun _ e => hne (Hull.deck_ext (reg hp) e)⟩

omit [Hull] in
private lemma iso (d : deck p) : Isometry d.val :=
  Keel.deck_iso hp d

omit [Hull] in
private lemma bank (d : deck p) (z w : ℍ) :
    wake d z ≤ dist z w + wake d w + dist w z :=
  ((dist_triangle _ w _).trans
    (add_le_add_left (dist_triangle _ (d.val w) _) _)).trans_eq
      (by rw [(iso hp d).dist_eq]; rfl)

private def Low (d : deck p) (z : ℍ) : Prop :=
  d ≠ 1 ∧ ∀ h : deck p, h ≠ 1 → wake d z ≤ wake h z

omit [Keel] in
private lemma lowest (z : ℍ) (d : deck p) (hne : d ≠ 1) :
    ∃ h : deck p, Low h z ∧ wake h z ≤ wake d z := by
  let B := {h : deck p | wake h z ≤ wake d z} ∩ {1}ᶜ
  have hb : B.Finite := (finite hp z _).inter_of_left _
  obtain ⟨h,m,t⟩ := B.exists_min_image (fun h => wake h z) hb ⟨d, le_refl (wake d z), hne⟩
  refine ⟨h, ⟨m.2, fun h' hn => ?_⟩, m.1⟩
  rcases le_total (wake d z) (wake h' z) with l | l
  · exact m.1.trans l
  · exact t h' ⟨l,hn⟩

-- Transport a lifting pair.
private lemma at_lift (x y z : ℍ) (e : p x = p z) (e' : p y = p x) (n : y ≠ x) :
    ∃ u, p u = p z ∧ u ≠ z ∧ dist u z = dist y x := by
  obtain ⟨d,rfl⟩ := (reg hp).transitive e
  refine ⟨d.val y, ?_, d.val.injective.ne n, (iso hp d).dist_eq _ _⟩
  rwa [deck_act d, deck_act d]

omit [Keel] in
private lemma fiber_deck (x y : ℍ) (e : p y = p x) (n : y ≠ x) :
    ∃ d : deck p, d.val x = y ∧ d ≠ 1 := by
  obtain ⟨d,rfl⟩ := (reg hp).transitive e.symm
  exact ⟨d,rfl,by rintro rfl; exact n rfl⟩

private lemma Low.le {d : deck p} (h : Low d z)
    {x y : ℍ} (e : p x = p z) (e' : p y = p x) (n : y ≠ x) :
    wake d z ≤ dist y x := by
  obtain ⟨u,eu,nu,s⟩ := at_lift hp _ _ _ e e' n
  obtain ⟨d',rfl,hd⟩ := fiber_deck hp _ _ eu nu
  rw [← s]
  exact h.2 d' hd

-- Very small displacement implies escape, by discreteness.
-- cf. TackStep's orbit growth (uses a fixed orbit).
public lemma escape {α : Type*} {l : Filter α} (f : α → ℍ)
    (h : ∀ ε > 0, ∀ᶠ a in l, ∃ y, p y = p (f a) ∧ y ≠ f a ∧ dist y (f a) < ε) :
    Tendsto (p ∘ f) l (cocompact S) := by
  refine hasBasis_cocompact.ge_iff.mpr fun K hK =>
    disjoint_principal_left.mp (Disjoint.mono_left principal_le_nhdsSet
      (hK.disjoint_nhdsSet_left.mpr fun t _ => ?_))
  obtain ⟨z,rfl⟩ := (reg hp).surj t
  have homeo := (reg hp).cover.isLocalHomeomorph
  obtain ⟨u,o,m,j⟩ := homeo.isLocallyInjective z
  obtain ⟨r,rp,b⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds m)
  have a : 0 < r/2 := half_pos rp
  refine disjoint_of_disjoint_of_mem disjoint_compl_right
    (homeo.isOpenMap.image_mem_nhds (ball_mem_nhds z a)) ?_
  rw [mem_map]
  filter_upwards [h _ a] with x hx
  rintro ⟨w,bw,e⟩
  obtain ⟨y,ey,n,d⟩ := hx
  obtain ⟨v,ev,ne,eq⟩ := at_lift hp _ _ w e.symm ey n
  have : dist v z < r :=
    lt_of_le_of_lt (dist_triangle v w z) (by linarith only [d,eq,mem_ball.mp bw])
  exact ne (j (b this) (b (ball_subset_ball (half_le_self rp.le) bw)) ev)

-- Thanks to rigidity, a lowest mover somewhere remains a lowest
-- mover anywhere with small displacement.
private def Persists (p : ℍ → S) (δ : ℝ) : Prop :=
  ∀ d : deck p, (∃ z, Low d z) → ∀ z, wake d z ≤ δ → Low d z

private lemma persists : ∃ δ > 0, Persists p δ := by
  obtain ⟨δ,m,r⟩ := ShortDisplacements.rigidity (reg hp).cover
  refine ⟨δ/2, half_pos m, ?_⟩
  rintro d ⟨z,h⟩ w hδ
  refine ⟨h.1, fun e hn => ?_⟩
  by_contra! lt
  have a : wake d w < δ := hδ.trans_lt (half_lt_self m)
  exact lt.not_ge ((r w _ _ (mover hp h.1) (mover hp hn) a (lt.trans a) z w).mp
    (h.2 e hn))

section Thin
variable [PreconnectedSpace S] [MeasurableSpace S] [BorelSpace S]
variable (hg : Fits .hyp p g) [IsFiniteMeasure g.area]
include hg

-- A projected disk is either injective (so engulfs a definite mass)
-- or gives a short mover.
private lemma thin (ε : ℝ) (he : 0 < ε) :
    ∃ R > 0, ∀ z : ℍ, R ≤ g.d (p z) (p I) →
      ∃ d : deck p, Low d z ∧ wake d z < ε := by
  let := g.metricSpace
  obtain ⟨h,hh⟩ := Keel.plane_gown .hyp
  change ConformalMetric ℍ at h
  have pos : 0 < h.area (ball I (ε/2)) := measure_ball_pos _ _ (half_pos he)
  have : ProperSpace S := ⟨(Keel.mile hp hg).compact⟩
  obtain ⟨K, -, k, t⟩ :=
    MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top g.area _) pos.ne'
  obtain ⟨R,b⟩ := k.isBounded.subset_closedBall (p I)
  refine ⟨max ε (ε/2 + R), he.trans_le (le_max_left ..), fun z depth => ?_⟩
  let u : ℍ ≃ₜ ℍ := Homeomorph.smul z.toSL2R
  have ui : u I = z := z.toSL2R_smul_I
  have hi : Isometry u := isometry_smul ℍ z.toSL2R
  have hu : Hol u := Axis.smul_hol z.toSL2R
  have hp' : Hol p := hp.hol
  have near x (hx : x ∈ ball I (ε/2)) : dist z (u x) < ε/2 := by
    rwa [← ui, hi.dist_eq, dist_comm]
  have : ¬ InjOn (p ∘ u) (ball I (ε/2)) := by
    intro j
    have pull : h.Pull g p := Keel.pull hg hh
    have hol := hp'.comp hu
    have lh := (reg hp).cover.isLocalHomeomorph.comp u.isLocalHomeomorph
    have pu : h.Pull h u := Keel.isom_pull hh hu hi
    refine t.not_ge (((pull.comp pu hp' hu).area_image
      hol lh measurableSet_ball j).ge.trans (measure_mono ?_))
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨trivial, fun m => ?_⟩
    have l : dist (p z) (p (u x)) < ε/2 :=
      ((Keel.mile hp hg).d_le _ _).trans_lt (near _ hx)
    apply ((le_max_right _ _).trans depth).not_gt
    change dist (p z) (p I) < ε/2 + R
    exact (dist_triangle ..).trans_lt (add_lt_add_of_lt_of_le l (mem_closedBall.mp (b m)))
  unfold InjOn at this
  push Not at this
  obtain ⟨x,hx,y,hy,e,n⟩ := this
  obtain ⟨d,ed,nd⟩ := fiber_deck hp (u y) (u x) e (u.injective.ne n)
  obtain ⟨d',low,l⟩ := lowest hp z d nd
  refine ⟨d',low,l.trans_lt ((dist_triangle_right _ z (u x)).trans_lt ?_)⟩
  rw [← ed, (iso hp d).dist_eq, ed]
  linarith only [near _ hx, near _ hy]

omit [Hull] [MeasurableSpace S] [BorelSpace S] [IsFiniteMeasure g.area] in
private lemma rewind {R δ : ℝ} (rp : 0 < R) (stick : Persists p δ)
    (shallow : ∀ y, R ≤ g.d (p y) (p I) →
      ∃ d : deck p, Low d y ∧ wake d y < δ)
    (deep : R ≤ g.d (p z) (p I)) (direct : g.d (p z) (p I) = dist I z)
    {d : deck p} (low : Low d z) :
    wake d I ≤ R + δ + R := by
  obtain ⟨f,i,b,e⟩ : ∃ f : ℝ → ℍ, Isometry f ∧ f 0 = I ∧ f (dist I z) = z :=
    Keel.line (k := .hyp) _ _
  have rd := deep.trans_eq direct
  have far {t} (ht : t ∈ Icc R (dist I z)) : R ≤ g.d (p (f t)) (p I) := by
    have k := g.d_triangle (p z) (p (f t)) (p I)
    have l : g.d (p z) (p (f t)) ≤ dist I z - t := calc
      _ ≤ dist z (f t) := (Keel.mile hp hg).d_le z (f t)
      _ = dist I z - t := by
        conv_lhs => arg 1; rw [← e]
        rw [i.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [l, k, direct, ht.1]
  have small {y} (h : R ≤ g.d (p y) (p I)) (l : Low d y) : wake d y < δ :=
    let ⟨_,a,m⟩ := shallow y h; (l.2 _ a.1).trans_lt m
  have no : wake d (f R) ≤ δ := by
    by_contra! k
    have c : Continuous (fun t => wake d (f t)) :=
      (d.val.continuous.comp i.continuous).dist i.continuous
    have m : wake d (f (dist I z)) < δ := e.symm ▸ small deep low
    obtain ⟨t,ht,u⟩ := intermediate_value_Icc' rd c.continuousOn ⟨m.le,k.le⟩
    exact (small (far ht) (stick d ⟨_,low⟩ _ u.le)).ne u
  have eq : dist (f R) I = R := by
    rw [← b, i.dist_eq, Real.dist_eq, sub_zero, abs_of_pos rp]
  have := bank hp d I (f R)
  rw [dist_comm I, eq] at this
  exact this.trans (by gcongr)

private def current (d : deck p) : Filter S :=
  map p (comap (wake d) (𝓝 0))

private lemma currents :
    ∃ B : Set (deck p), B.Finite ∧ (∀ d ∈ B, ∃ z, Low d z) ∧
      cocompact S ≤ ⨆ d ∈ B, current d := by
  obtain ⟨δ,dp,j⟩ := persists hp
  obtain ⟨R,rp,h⟩ := thin hp hg δ dp
  let B := {d : deck p | wake d I ≤ R + δ + R} ∩ {d | ∃ z, Low d z}
  have b : B.Finite := (finite hp I _).inter_of_left _
  refine ⟨B,b,fun _ m => m.2, fun u hu => ?_⟩
  have : ∀ᶠ t in 𝓝 0, ∀ d ∈ B, ∀ z, wake d z = t → p z ∈ u := by
    apply (eventually_all_finite b).mpr
    intro d m
    have hd : u ∈ current d := (mem_iSup.mp (mem_iSup.mp hu d)) m
    obtain ⟨v,v0,hv⟩ := mem_comap.mp (mem_map.mp hd)
    filter_upwards [v0] with _ ht z rfl
    exact hv ht
  obtain ⟨ε,ep,q⟩ := Metric.eventually_nhds_iff.mp this
  obtain ⟨T,-,t⟩ := thin hp hg ε ep
  have m := Keel.mile hp hg
  filter_upwards [(m.compact (p I) (max R T)).compl_mem_cocompact] with x deep
  obtain ⟨z,rfl,e⟩ := m.lift I x
  change ℍ at z
  change ¬ g.d (p z) (p I) ≤ _ at deep
  obtain ⟨rd,td⟩ : R ≤ g.d (p z) (p I) ∧ T ≤ g.d (p z) (p I) :=
    max_le_iff.mp (lt_of_not_ge deep).le
  obtain ⟨d,l,k⟩ := t _ td
  have db := rewind hp hg rp j h rd ((g.d_comm _ _).trans e) l
  refine q (y := wake d z) ?_ d ⟨db,z,l⟩ z rfl
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ wake d z from dist_nonneg)]

end Thin

local notation "G" => SL(2, ℝ)

section
omit hp [Hull] [Keel]

private def mark (w y : ℝ) : ℝ := 2 * Real.arsinh (w / (2*y))

private lemma horiz (x : ℝ) (z : ℍ) :
    dist (x +ᵥ z) z = mark |x| z.im := by
  rw [dist_eq, vadd_im, Real.sqrt_mul_self z.im_pos.le,
    coe_vadd, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
  rfl

private lemma mark_lim : Tendsto (mark 1) atTop (𝓝 0) := by
  have a : Tendsto (fun y : ℝ => 2*y) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  unfold mark
  simpa only [Real.arsinh_zero,mul_zero] using (a.const_div_atTop 1).arsinh.const_mul 2

private lemma mark_pos {y} (hy : 0 < y) : 0 < mark 1 y := by
  refine mul_pos (by norm_num : (0:ℝ)<2) ?_
  rw [← Real.arsinh_zero, Real.arsinh_lt_arsinh]
  positivity

private lemma mark_lt {x y} (hx : 0 < x) (hy : 0 < y) :
    mark 1 x < mark 1 y ↔ y < x := by
  rw [mark, mark, mul_lt_mul_iff_right₀ (by norm_num), Real.arsinh_lt_arsinh,
    one_div_lt_one_div (by positivity) (by positivity), mul_lt_mul_iff_right₀ (by norm_num)]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] in
private lemma periodic {f : ℍ → S} {s : ℝ} (hs : |s| = 1)
    (h : ∀ z, f (s +ᵥ z) = f z) (z) (n : ℤ) : f ((n : ℝ) +ᵥ z) = f z := by
  have a : Function.Periodic (fun t : ℝ => f (t +ᵥ z)) s := by
    intro t; dsimp; rw [add_comm, add_vadd, h]
  have b : Function.Periodic (fun t : ℝ => f (t +ᵥ z)) 1 := by
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hs with rfl | rfl
    · exact a
    · simpa using a.neg
  simpa using b.int_mul n 0

private lemma vert_eq (x y : ℍ) (e : x.im = y.im) :
    (y.re - x.re) +ᵥ x = y := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · simp
  · simpa using e

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] in
private lemma close (f : ℍ → S) (h : ∀ z (n : ℤ), f ((n : ℝ) +ᵥ z) = f z)
    (x y : ℍ) (e : f x = f y) (i : y.im = x.im)
    (sep : ∀ z, f z = f y → z ≠ y → mark 1 y.im ≤ dist z y) :
    ∃ n : ℤ, x = (n : ℝ) +ᵥ y := by
  let t := x.re - y.re
  let n := round t
  refine ⟨n, ?_⟩
  let z := (t - n) +ᵥ y
  have a : (n : ℝ) +ᵥ z = x := by
    rw [← add_vadd, add_sub_cancel]
    exact vert_eq y x i
  suffices z = y by rw [← this, a]
  by_contra ne
  apply (sep z (by rw [← h z n, a, e]) ne).not_gt
  unfold z
  rw [horiz, mark, mark, mul_lt_mul_iff_right₀ (by norm_num), Real.arsinh_lt_arsinh,
    div_lt_div_iff_of_pos_right (by have := y.im_pos; positivity)]
  exact (abs_sub_round t).trans_lt (by norm_num)

end

@[expose] public def summit (p : ℍ → S) (a : G) : Filter S :=
  map (fun z : ℍ => p (a • z)) (comap UpperHalfPlane.im atTop)

@[expose] public def Fan (p : ℍ → S) (a : G) : Prop :=
  (∀ z (n : ℤ), p (a • ((n : ℝ) +ᵥ z)) = p (a • z)) ∧
    ∃ H > 0, ∀ x y : ℍ, H < x.im → H < y.im →
      p (a • x) = p (a • y) →
      ∃ n : ℤ, x = (n : ℝ) +ᵥ y

omit hp [Hull] [Keel] [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] in
private lemma summit_eq {a : G} {d : deck p}
    (m : ∀ z : ℍ, wake d (a • z) = mark 1 z.im) :
    summit p a = current d := by
  rw [summit, current, ← Function.comp_def, ← map_map]
  congr 1
  apply le_antisymm
  · rw [map_le_iff_le_comap, comap_comap, ← tendsto_iff_comap]
    exact (mark_lim.comp tendsto_comap).congr' (Eventually.of_forall (fun z => (m z).symm))
  · refine (((atTop_basis' (1 : ℝ)).comap _).map _).ge_iff.mpr fun H h => ?_
    have hp' : 0 < H := lt_of_lt_of_le zero_lt_one h
    filter_upwards [preimage_mem_comap (gt_mem_nhds (mark_pos hp'))] with z hz
    let y := a⁻¹ • z
    have eq : a • y = z := smul_inv_smul _ _
    refine ⟨y, show H ≤ y.im from ((mark_lt y.im_pos hp').mp ?_).le, eq⟩
    rw [← m, eq]
    exact hz

private lemma fan {d : deck p} (low : Low d z) (nh : current d ≠ ⊥) :
    ∃ a : G, Fan p a ∧ summit p a = current d := by
  have nh' : (comap (wake d) (𝓝 0)).NeBot :=
    ⟨fun e => nh (by rw [current,e,map_bot])⟩
  obtain ⟨h,i,-,n⟩ := mover hp low.1
  obtain ⟨a,s,u,k⟩ := ShortDisplacements.normal h i n (fun ε ep =>
    (tendsto_comap (f := wake d) |>.eventually (gt_mem_nhds ep)).exists)
  have m z : wake d (a • z) = mark 1 z.im := by
    rw [wake, k, (isometry_smul ℍ a).dist_eq, horiz, u]
  have j (z : ℍ) (r : ℤ) : p (a • ((r : ℝ) +ᵥ z)) = p (a • z) :=
    periodic (f := (fun z => p (a • z))) u (fun x => by rw [← k, deck_act d]) z r
  obtain ⟨δ,dp,t⟩ := persists hp
  obtain ⟨H,hH,b⟩ := (atTop_basis' (1 : ℝ)).eventually_iff.mp
    (mark_lim.eventually (gt_mem_nhds dp))
  have high (x : ℍ) (hx : H < x.im) : Low d (a • x) :=
    t _ ⟨z, low⟩ _ ((m x).trans_le (le_of_lt (b hx.le)))
  -- At another point of the same orbit in the horodisk,
  -- the minimal displacement again equals that of d.
  -- This forces the heights equal.
  have cmp (x y : ℍ) (hx : H < x.im) (e : p (a • x) = p (a • y)) :
      y.im ≤ x.im := by
    rw [← not_lt, ← mark_lt y.im_pos x.im_pos, not_lt, ← m, ← m]
    exact (high x hx).le hp e.symm (deck_act d _) (n _)
  refine ⟨a, ⟨j, H, zero_lt_one.trans_le hH, fun x y hx hy e => ?_⟩, summit_eq m⟩
  refine close (fun z => p (a • z)) j x y e
    ((cmp _ _ hx e).antisymm (cmp _ _ hy e.symm)) (fun w ew nw => ?_)
  have iso := isometry_smul ℍ a
  rw [← m, ← iso.dist_eq w y]
  exact (high y hy).le hp rfl ew (iso.injective.ne nw)

private lemma out {d : deck p} (h : d ≠ 1) : current d ≤ cocompact S := by
  refine escape hp id fun ε ep => ?_
  filter_upwards [preimage_mem_comap (gt_mem_nhds ep)] with x hx
  exact ⟨d.val x, deck_act d x, (mover hp h).2.2.2 x, hx⟩

public theorem fans [PreconnectedSpace S] [MeasurableSpace S] [BorelSpace S]
    (hg : Fits .hyp p g) [IsFiniteMeasure g.area] :
    ∃ F : Set (Filter S), F.Finite ∧ sSup F = cocompact S ∧
      ∀ l ∈ F, ∃ a : G, Fan p a ∧ summit p a = l := by
  obtain ⟨B,b,t,h⟩ := currents hp hg
  refine ⟨current '' B \ {⊥}, (b.image _).sdiff, le_antisymm (sSup_le ?_) (h.trans ?_), ?_⟩
  · rintro _ ⟨⟨d,m,rfl⟩,-⟩
    obtain ⟨_,hm⟩ := t d m
    exact out hp hm.1
  · refine iSup₂_le fun d m => ?_
    by_cases e : current d = ⊥
    · rw [e]; exact bot_le
    exact le_sSup ⟨⟨d,m,rfl⟩,e⟩
  · rintro _ ⟨⟨d,m,rfl⟩,n⟩
    obtain ⟨_,hm⟩ := t d m
    exact fan hp hm n

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.ThinGeometry
