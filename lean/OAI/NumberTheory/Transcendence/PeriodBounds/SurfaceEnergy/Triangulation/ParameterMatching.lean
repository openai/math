module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.TriangleFilling
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.BoundaryRegularity

/-!
# Matching parameters

*Arithmetic estimates* §C7 (6518), smooth triangulation.

`Bindings.sew`: once bindings produced, get new bindings now respecting
all parameters (twins and prescribed sides). Edge parametrizations are
smooth diffeomorphic up to reversal. Orientation checked by testing
tangent vectors. To fill with new tiles, see Dial.

Uses MetricMesh.Selvedge.
With twirl witnesses retained (as in my ReseamProof).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioo (0:ℝ) 1

private lemma uniq : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc zero_lt_one

/-- Chain rule with inner argument smooth. -/
lemma derive {f : ℝ → ℂ} {p : ℝ → ℝ} {s v : ℝ}
    (m : MapsTo p I I) (hs : s ∈ I) (dp : HasDerivAt p v s)
    (sm : ContDiffWithinAt ℝ ∞ f I (p s)) :
    derivWithin (f ∘ p) I s = v • derivWithin f I (p s) :=
  (((sm.differentiableWithinAt (by simp)).hasDerivWithinAt).scomp s
    dp.hasDerivWithinAt m).derivWithin (uniq s hs)

def back (s : ℝ) := 1-s

lemma back_maps : MapsTo back I I := fun _ => one_sub_mem
lemma back_twice (s) : back (back s) = s := sub_sub_cancel ..

lemma back_deriv (s) : HasDerivAt back (-1) s := (hasDerivAt_id' s).const_sub _

lemma back_smooth : ContDiff ℝ ∞ back := by unfold back; fun_prop

variable {S T ι κ : Type} [TopologicalSpace S] [TopologicalSpace T]
  {c : Coordinates S} {U : Set S} {π : T → S} {A : Set T}
  {t : ι → ℂ → T} {e : Edge ι}

def speed (c : Coordinates S) (π : T → S) (b : ℝ → T) (s : ℝ) :=
  derivWithin (c.read (π (b s)) ∘ π ∘ b) I s

def RegularArc (c : Coordinates S) (π : T → S) (b : ℝ → T) : Prop :=
  ∀ s ∈ I, ContDiffWithinAt ℝ ∞ (c.read (π (b s)) ∘ π ∘ b) I s ∧ speed c π b s ≠ 0

namespace Parade
variable {b : ℝ → T}

private lemma roll (h : Parade c U π A t) (m : MapsTo b I (stroke t e '' I))
    (ct : ContinuousOn b I) (sm : RegularArc c π b) :
    ∃ f, ContDiff ℝ ∞ f ∧ MapsTo f I I ∧ EqOn (stroke t e ∘ f) b I := by
  choose! p mp q using fun s hs => m (x := s) hs
  have cp : ContinuousOn p I := by
    let := h.piece.hausdorff
    have emb := ((h.stroke_cont e).domRestrict.isClosedEmbedding (h.stroke_inj e).injective).isEmbedding
    have : Continuous (show I → I from fun s => ⟨p s, mp _ s.property⟩) :=
      emb.continuous_iff.mpr (ct.domRestrict.congr (fun s => (q _ s.property).symm))
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp this)
  suffices ContDiffOn ℝ ∞ p I by
    obtain ⟨f,d,eq⟩ := extend_Icc this
    exact ⟨f,d,fun s hs => by rw [eq hs]; exact mp s hs,
      fun s hs => by rw [Function.comp_apply, eq hs, q s hs]⟩
  intro s hs
  let a := π (b s)
  have ha : π (stroke t e (p s)) ∈ c.src a := by rw [q s hs]; exact c.center a
  let W := edge e.2 ∘ p
  have tend : Tendsto W (𝓝[I] s) (𝓝[patch] (W s)) :=
    (((continuous_edge _).continuousAt).comp_continuousWithinAt (cp s hs)).tendsto_nhdsWithin
      (fun _ hu => edge_mem _ (mp _ hu))
  obtain ⟨g,d,v⟩ := (h.good e.1).model (edge_mem _ (mp s hs)) ha
  obtain ⟨g,rfl,n⟩ := d.chart
  let r := c.read a ∘ π ∘ b
  have near : ∀ᶠ u in 𝓝[I] s, W u ∈ g.source ∧ r u = g (W u) := by
    filter_upwards [tend.eventually v, tend.eventually
      (mem_nhdsWithin_of_mem_nhds (g.open_source.mem_nhds n)), self_mem_nhdsWithin]
      with u hv hn hu
    exact ⟨hn, (congrArg (c.read a ∘ π) (q u hu).symm).trans hv⟩
  have inv : ContDiffAt ℝ ∞ g.symm (r s) := by
    rw [(mem_of_mem_nhdsWithin hs near).2]
    exact (Signed.symm (g.map_source n) (by rwa [g.left_inv n])).smooth
  have read : ContDiffWithinAt ℝ ∞ (g.symm ∘ r) I s :=
    inv.comp_contDiffWithinAt s (sm s hs).1
  refine ((weight_smooth (e.2+1)).contDiffAt.comp_contDiffWithinAt s read).congr_of_eventuallyEq_of_mem
    ?_ hs
  filter_upwards [near] with u hu
  simp only [Function.comp_apply, hu.2, g.left_inv hu.1]
  exact (wt_edge_second ..).symm

private lemma dial_of_pos (h : Parade c U π A t) {f}
    (d : ContDiff ℝ ∞ f) (m : MapsTo f I I)
    (l : stroke t e (f 0) ∈ A) (r : stroke t e (f 1) ∈ A)
    (pos : ∀ s ∈ I, 0 < deriv f s) : Dial f := by
  have lt := strictMonoOn_of_deriv_pos (convex_Icc ..) d.continuous.continuousOn
    (fun s hs => pos s (interior_subset hs)) (by simp) (by simp) zero_lt_one
  have a := m (show (0:ℝ) ∈ I by simp)
  have b := m (show (1:ℝ) ∈ I by simp)
  refine ⟨d, a.1.eq_or_lt.resolve_right ?_ |>.symm, b.2.eq_or_lt.resolve_right ?_, fun hs => pos _ hs⟩
  · exact fun p => h.unmarked ⟨p,lt.trans_le b.2⟩ l
  · exact fun p => h.unmarked ⟨a.1.trans_lt lt,p⟩ r

/-- The edge parameter either increases or decreases. To exclude the latter,
one may test tangents under an extra proposition P. -/
lemma wind (h : Parade c U π A t) (m : MapsTo b I (stroke t e '' I))
    (ct : ContinuousOn b I) (sm : RegularArc c π b)
    (bl : b 0 ∈ A) (br : b 1 ∈ A)
    (P : Prop)
    (test : P → ∀ s ∈ J, ∀ r ∈ J, stroke t e r = b s → ∀ w,
      0 < blade (tangent c π t (π (b s)) e r) w → 0 ≤ blade (speed c π b s) w) :
    ∃ p, Dial p ∧
      (EqOn (stroke t e ∘ p) b I ∨ ¬ P ∧ EqOn (stroke t e ∘ p) (b ∘ back) I) := by
  obtain ⟨f,d,mf,q⟩ := h.roll m ct sm
  have eq (s) (hs : s ∈ I) : stroke t e (f s) = b s := q hs
  have l : stroke t e (f 0) ∈ A := by rwa [eq 0 (by simp)]
  have r : stroke t e (f 1) ∈ A := by rwa [eq 1 (by simp)]
  have reg s hs := h.regular (mf hs)
    (show π (stroke t e (f s)) ∈ c.src (π (b s)) by rw [eq s hs]; exact c.center _)
  have tan (s) (hs : s ∈ I) : speed c π b s =
      deriv f s • tangent c π t (π (b s)) e (f s) := by
    unfold speed tangent
    rw [← derive mf hs ((d.differentiable (by simp) s).hasDerivAt) (reg s hs).1]
    exact derivWithin_congr
      (fun x hx => congrArg (c.read _ ∘ π) (q hx).symm)
      (congrArg (c.read _ ∘ π) (q hs).symm)
  by_cases all : ∀ s ∈ I, 0 < deriv f s
  · exact ⟨_, h.dial_of_pos d mf l r all, .inl q⟩
  have neg (s) (hs : s ∈ I) : deriv f s < 0 := by
    by_contra! u
    push Not at all
    obtain ⟨x,hx,v⟩ := all
    obtain ⟨y,hy,z⟩ := isPreconnected_Icc.intermediate_value₂ hx hs
      (d.continuous_deriv (by simp)).continuousOn continuousOn_const v u
    exact (sm y hy).2 (by rw [tan y hy, z, zero_smul])
  have dial : Dial (f ∘ back) := by
    refine h.dial_of_pos (d.comp back_smooth) (mf.comp back_maps)
      (e := e) (by simpa [back] using r) (by simpa [back] using l) (fun s hs => ?_)
    rw [((d.differentiable (by simp) _).hasDerivAt.comp s (back_deriv s)).deriv]
    simpa using neg _ (back_maps hs)
  refine ⟨_,dial,.inr ⟨fun P' => ?_, fun _ hs => q (back_maps hs)⟩⟩
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr (show (0:ℝ) < 1 from zero_lt_one)
  have hx' := Ioo_subset_Icc_self hx
  have fx : f x ∈ J := by
    rw [← dial.image_open]
    exact ⟨back x, one_sub_mem_Ioo hx, by rw [Function.comp_apply, back_twice]⟩
  obtain ⟨w,p⟩ := blade_positive (reg x hx').2
  have bad := test P' x hx _ fx (eq x hx') w p
  rw [tan x hx', blade_smul] at bad
  exact (mul_neg_of_neg_of_pos (neg x hx') p).not_ge bad

end Parade

section
variable {b : ℝ → T}

omit [TopologicalSpace T] in
lemma RegularArc.speed_comp (h : RegularArc c π b)
    {p : ℝ → ℝ} (m : MapsTo p I I)
    {s v} (hs : s ∈ I) (dp : HasDerivAt p v s) :
    speed c π (b ∘ p) s = v • speed c π b (p s) :=
  derive m hs dp (h _ (m hs)).1

omit [TopologicalSpace T] in
lemma RegularArc.comp (h : RegularArc c π b)
    {p : ℝ → ℝ} (m : MapsTo p I I)
    (sm : ContDiff ℝ ∞ p) {v} (dp : ∀ s, HasDerivAt p v s) (ne : v ≠ 0) :
    RegularArc c π (b ∘ p) := by
  intro s hs
  refine ⟨(h _ (m hs)).1.comp s (sm.contDiffOn _ hs) m, ?_⟩
  rw [h.speed_comp m hs (dp s)]
  exact smul_ne_zero ne (h _ (m hs)).2

namespace Bindings
variable {M : Mesh ι}

lemma paired (h : Bindings c U π A t M) (ne : M.twin e ≠ e) :
    ∃ p, Dial p ∧ EqOn (stroke t e ∘ p) (stroke t (M.twin e) ∘ back) I := by
  let g := M.twin e
  have sm : RegularArc c π (stroke t g) := fun s hs => h.regular hs (c.center _)
  refine (h.toParade.wind (e := e) ?_
    ((h.stroke_cont g).comp back_smooth.continuous.continuousOn back_maps)
    (sm.comp back_maps back_smooth back_deriv (by simp)) ?_ ?_ True ?_).imp ?_
  · rw [← h.stroke_twin_closed]
    exact (mapsTo_image _ _).comp back_maps
  · simpa [back] using h.finish g
  · simpa [back] using h.start g
  · intro _ s hs r hr q w p
    rw [sm.speed_comp back_maps (Ioo_subset_Icc_self hs) (back_deriv s), blade_smul]
    have n := h.toParade.gap (f := g) hr (show back s ∈ J from one_sub_mem_Ioo hs) q ne.symm
      (by rw [q]; exact c.center _) p
    exact (mul_pos_of_neg_of_neg (by simp) n).le
  · rintro p ⟨d,q⟩
    exact ⟨d, q.resolve_right (fun v => v.1 trivial)⟩

end Bindings

end

variable {M : Mesh ι} {D : Set ℝ}

namespace Gap
variable (d : Gap D)

lemma smooth : ContDiff ℝ ∞ d.param := by unfold param; fun_prop
lemma zero : d.param 0 = d.lo := by simp [param]
lemma one : d.param 1 = d.hi := by simp [param]
lemma line : d.param = AffineMap.lineMap d.lo d.hi := by
  ext; simp [param, AffineMap.lineMap_apply_module]
lemma derivative (s) : HasDerivAt d.param (d.hi - d.lo) s := by
  rw [d.line]
  exact AffineMap.hasDerivAt_lineMap
lemma image : d.param '' I = Icc d.lo d.hi := by
  rw [d.line, ← segment_eq_image_lineMap, segment_eq_Icc d.lt.le]
lemma image_open : d.param '' J = Ioo d.lo d.hi := by
  rw [d.line, ← openSegment_eq_image_lineMap, openSegment_eq_Ioo d.lt]
lemma maps (m : Marks D) : MapsTo d.param I I := by
  rw [mapsTo_iff_image_subset, d.image]
  exact Icc_subset_Icc (m.sub d.left).1 (m.sub d.right).2
lemma open_sub (m : Marks D) : Ioo d.lo d.hi ⊆ J :=
  Ioo_subset_Ioo (m.sub d.left).1 (m.sub d.right).2
lemma open_mem {s} (hs : s ∈ J) : d.param s ∈ Ioo d.lo d.hi := by
  rw [← d.image_open]; exact mem_image_of_mem _ hs

lemma ext {x y : Gap D} (a : x.lo = y.lo) (b : x.hi = y.hi) : x = y := by
  cases x; cases y; cases a; cases b; rfl

end Gap

/-- Tilings marked on all the prescribed sides. -/
structure Ticked (c : Coordinates S) (U : Set S) (π : T → S)
    (A : Set T) (b : κ → ℝ → T) (D : Set ℝ) : Prop where
  sides : Sides c U π b
  marks : Marks D
  align (i s) : s ∈ I → (b i s ∈ A ↔ s ∈ D)

variable {b : κ → ℝ → T}

lemma Sides.tick [Finite κ] (h : Sides c U π b) {A₀ : Set T} (fin : A₀.Finite) :
    ∃ D₀ : Set ℝ, Marks D₀ ∧ ∀ D, Marks D → D₀ ⊆ D →
      ∃ A, A₀ ⊆ A ∧ A.Finite ∧ Ticked c U π A b D := by
  let F i := J ∩ b i ⁻¹' A₀
  have finite (i) : (F i).Finite :=
    fin.of_injOn (f := b i) (fun _ hs => hs.2)
      (fun _ hs _ hu q => (h.disjoint hs.1 (Ioo_subset_Icc_self hu.1) q).2)
  refine ⟨insert 0 (insert 1 (⋃ i, F i)), ⟨?_, by simp, by simp,
    ((finite_iUnion finite).insert _).insert _⟩, fun D m sub => ?_⟩
  · simp only [insert_subset_iff, iUnion_subset_iff]
    exact ⟨by simp, by simp, fun i s hs => Ioo_subset_Icc_self hs.1⟩
  refine ⟨A₀ ∪ (⋃ i, b i '' D), subset_union_left, fin.union (finite_iUnion fun i =>
    m.finite.image _), h, m, fun i s hs => ⟨?_, fun hd => .inr (mem_iUnion.mpr
      ⟨i, mem_image_of_mem _ hd⟩)⟩⟩
  rcases hs.1.eq_or_lt with e|l
  · exact fun _ => e ▸ m.zero
  rcases hs.2.eq_or_lt with e|r
  · exact fun _ => e.symm ▸ m.one
  rintro (a|a)
  · exact sub (.inr (.inr (mem_iUnion.mpr ⟨i,⟨l,r⟩,a⟩)))
  · obtain ⟨j,u,hu,q⟩ := mem_iUnion.mp a
    exact (h.disjoint ⟨l,r⟩ (m.sub hu) q.symm).2.symm ▸ hu

/-- The prescribed-parameter clause of Respects at one gap. -/
def Follows (c : Coordinates S) (U : Set S) (π : T → S)
    (b : κ → ℝ → T) (g : κ × Gap D) (r : ℝ → T) :=
  EqOn r (b g.1 ∘ g.2.param) I ∨
    ¬ PositiveSide c U π (b g.1) ∧ EqOn r ((b g.1 ∘ g.2.param) ∘ back) I

lemma Follows.image {g : κ × Gap D} {r : ℝ → T} (h : Follows c U π b g r) :
    r '' J = b g.1 '' Ioo g.2.lo g.2.hi := by
  rw [← g.2.image_open, ← image_comp]
  rcases h with h|⟨_,h⟩
  · exact (h.mono Ioo_subset_Icc_self).image_eq
  · have e : back '' J = J :=
      ((show MapsTo back J J from fun _ => one_sub_mem_Ioo).image_subset).antisymm
        (fun s hs => ⟨back s, one_sub_mem_Ioo hs, back_twice s⟩)
    rw [(h.mono Ioo_subset_Icc_self).image_eq, image_comp, e]

namespace Bindings

lemma gated [Finite ι] (h : Bindings c U π A t M) (k : Ticked c U π A b D)
    (i) (d : Gap D) :
    ∃ e ∈ M.rim, MapsTo (b i ∘ d.param) I (stroke t e '' I) := by
  let r := b i ∘ d.param
  have ct : ContinuousOn r I :=
    (k.sides.continuous _).comp d.smooth.continuous.continuousOn (d.maps k.marks)
  have conn : IsConnected (r '' J) :=
    (isConnected_Ioo zero_lt_one).image r (ct.mono Ioo_subset_Icc_self)
  have ok (x) (hx : x ∈ r '' J) : π x ∉ U ∧ x ∉ A := by
    obtain ⟨s,hs,rfl⟩ := hx
    have m := d.maps k.marks (Ioo_subset_Icc_self hs)
    exact ⟨k.sides.boundary i m, fun ha =>
      disjoint_left.mp d.adj (d.open_mem hs) ((k.align i _ m).mp ha)⟩
  obtain ⟨e,q⟩ := pickPart conn h.toParade.stroke_closed
    (fun x hx => by
      obtain ⟨e,_,m⟩ := h.rim_through (ok x hx).1 (ok x hx).2
      exact ⟨e,image_mono Ioo_subset_Icc_self m⟩)
    (fun x hx e f me mf => by
      have a : x ∈ stroke t e '' J := by rw [h.stroke_open_image]; exact ⟨me,(ok x hx).2⟩
      have b : x ∈ stroke t f '' J := by rw [h.stroke_open_image]; exact ⟨mf,(ok x hx).2⟩
      by_contra ne
      exact ne (((h.link ne x a).mp b).trans
        ((h.rim_eq _).mp ((h.lip _ _ a).mp (ok x hx).1))).symm)
  obtain ⟨x,hx⟩ := conn.nonempty
  have a : x ∈ stroke t e '' J := by
    rw [h.stroke_open_image]; exact ⟨(q x hx e).mpr rfl,(ok x hx).2⟩
  refine ⟨e,(h.lip _ _ a).mp (ok x hx).1, ?_⟩
  have map : MapsTo r J (stroke t e '' I) := fun s hs => (q _ (mem_image_of_mem _ hs) e).mpr rfl
  have cl := closure_Ioo (show (0:ℝ) ≠ 1 by simp)
  simpa [cl, (h.stroke_closed e).closure_eq] using map.closure_of_continuousOn (by rwa [cl])

lemma directed [Finite ι] (h : Bindings c U π A t M) (k : Ticked c U π A b D)
    (g : κ × Gap D) :
    ∃ e ∈ M.rim, ∃ p, Dial p ∧ Follows c U π b g (stroke t e ∘ p) := by
  obtain ⟨i,d⟩ := g
  obtain ⟨e,me,m⟩ := h.gated k i d
  have m' := d.maps k.marks
  have dp := sub_pos.mpr d.lt
  have sm : RegularArc c π (b i) := k.sides.smooth _
  refine ⟨e,me, h.toParade.wind m
    ((k.sides.continuous i).comp d.smooth.continuous.continuousOn m')
    (sm.comp m' d.smooth d.derivative dp.ne') ?_ ?_ _ ?_⟩
  · rw [Function.comp_apply, d.zero]; exact (k.align _ _ (k.marks.sub d.left)).mpr d.left
  · rw [Function.comp_apply, d.one]; exact (k.align _ _ (k.marks.sub d.right)).mpr d.right
  intro pos s hs r hr eq w pw
  rw [sm.speed_comp m' (Ioo_subset_Icc_self hs) (d.derivative s), blade_smul]
  refine mul_nonneg dp.le ?_
  obtain ⟨p,p₀,tend,q⟩ := h.toParade.enters hr (by rw [eq]; exact c.center _) pw
  have a := d.open_sub k.marks (d.open_mem hs)
  rw [speed, derivWithin_of_mem_nhds (Icc_mem_nhds a.1 a.2)]
  rw [eq,Function.comp_apply] at p₀ tend
  apply pos (d.param s) a p p₀ (tend.mono_right (nhdsWithin_mono _ (h.maps _).image_subset))
  refine (beam_deriv (c.read (π (b i (d.param s))) (π (stroke t e r))) w).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    ?_ self_mem_Ici
  rw [← Ioi_insert, nhdsWithin_insert]
  exact eventually_sup.mpr ⟨by simp [p₀, beam_zero, eq], q⟩

private lemma gap_id (k : Ticked c U π A b D)
    (u v : κ × Gap D)
    (eq : b u.1 '' Ioo u.2.lo u.2.hi = b v.1 '' Ioo v.2.lo v.2.hi) :
    u = v := by
  have aux (i j) (d d' : Gap D) (e : b i '' Ioo d.lo d.hi = b j '' Ioo d'.lo d'.hi) :
      i = j ∧ d'.lo ≤ d.lo ∧ d.hi ≤ d'.hi := by
    have get (s) (hs : s ∈ Ioo d.lo d.hi) : i = j ∧ s ∈ Ioo d'.lo d'.hi := by
      obtain ⟨u,hu,q⟩ := e.subset (mem_image_of_mem (b i) hs)
      obtain ⟨rfl,rfl⟩ := k.sides.disjoint (d.open_sub k.marks hs)
        (Ioo_subset_Icc_self (d'.open_sub k.marks hu)) q.symm
      exact ⟨rfl,hu⟩
    obtain ⟨s,hs⟩ := nonempty_Ioo.mpr d.lt
    exact ⟨(get s hs).1, (Ioo_subset_Ioo_iff d.lt).mp (fun s hs => (get s hs).2)⟩
  obtain ⟨a,l,r⟩ := aux _ _ _ _ eq
  obtain ⟨_,l',r'⟩ := aux _ _ _ _ eq.symm
  exact Prod.ext a (Gap.ext (l'.antisymm l) (r.antisymm r'))

lemma side (h : Bindings c U π A t M) (e) : M.side e = edge e.2 := by
  ext; simp [Mesh.side, h.positive]

/-- Simultaneous sewing along all bindings and fitting all sides. -/
lemma sew_twirl [Finite ι] (h : Bindings c U π A t M) (k : Ticked c U π A b D) :
    ∃ F : ι → ℂ → ℂ, (∀ i, ShortCalibration (F i)) ∧ (∀ i j, F i (corner j) = corner j) ∧
      let t' i := t i ∘ F i
      Bindings c U π A t' M ∧ M.Fits t' ∧ Respects c U π M t' b D := by
  -- Select an edge for each gap.
  choose f rim spec using h.directed k
  have im (g : κ × Gap D) :
      stroke t (f g) '' J = b g.1 '' Ioo g.2.lo g.2.hi := by
    obtain ⟨p,d,q⟩ := spec g
    simpa only [image_comp, d.image_open] using q.image
  have inj : Function.Injective f := fun u v eq => gap_id k u v (by rw [← im u, ← im v, eq])
  -- Choose parameters: prescribe on rim, on twins keep one, match the other.
  obtain ⟨n,⟨w⟩⟩ := Finite.exists_equiv_fin (Edge ι)
  have tw (e) : e ∈ M.rim ↔ w (M.twin e) = w e :=
    (h.rim_eq e).trans w.injective.eq_iff.symm
  have chooseP (e) :
      ∃ p, Dial p ∧ (∀ g, f g = e → Follows c U π b g (stroke t e ∘ p)) ∧
        (w e < w (M.twin e) → p = id) ∧
        (w (M.twin e) < w e → EqOn (stroke t e ∘ p) (stroke t (M.twin e) ∘ back) I) := by
    by_cases hit : e ∈ range f
    · obtain ⟨g,rfl⟩ := hit
      obtain ⟨p,d,q⟩ := spec g
      rw [(tw _).mp (rim g)]
      exact ⟨p,d,fun g' eg => (inj eg).symm ▸ q,by simp, by simp⟩
    by_cases lt : w (M.twin e) < w e
    · obtain ⟨p,d,q⟩ := h.paired (e := e) (fun eq => lt.ne (congrArg w eq))
      exact ⟨p,d,fun g eg => (hit ⟨g,eg⟩).elim, fun he => (lt.not_gt he).elim, fun _ => q⟩
    · exact ⟨_,Dial.id,fun g eg => (hit ⟨g,eg⟩).elim, fun _ => rfl, fun he => (lt he).elim⟩
  choose p d prescribed keep change using chooseP
  obtain ⟨F,whirl,stays,hu,q⟩ := h.fill_twirl p d
  let u i := t i ∘ F i
  change Bindings _ _ _ _ u M at hu
  change ∀ e, EqOn (stroke u e) _ _ at q
  have sew_lt (e) (lt : w (M.twin e) < w e) (s) (hs : s ∈ I) :
      stroke u e s = stroke u (M.twin e) (back s) := by
    rw [q e hs, change e lt hs, q (M.twin e) (back_maps hs), keep (M.twin e) (by rwa [M.invol])]
    rfl
  refine ⟨F,whirl,stays,hu,?_, f,inj,fun i d => ⟨rim (i,d),?_⟩⟩
  · intro e he s hs
    rw [hu.side, hu.side]
    change stroke u e s = stroke u (M.twin e) (back s)
    rw [tw] at he
    rcases lt_or_gt_of_ne he with l|l
    · exact sew_lt e l s hs
    rw [sew_lt (M.twin e) (by rwa [M.invol]) (back s) (back_maps hs), back_twice, M.invol]
  · rw [hu.side]
    rcases prescribed _ (i,d) rfl with yes|⟨no,rev⟩
    · exact .inl ((q _).trans yes)
    · exact .inr ⟨no,(q _).trans rev⟩

lemma sew [Finite ι] (h : Bindings c U π A t M) (k : Ticked c U π A b D) :
    ∃ t', Bindings c U π A t' M ∧ M.Fits t' ∧ Respects c U π M t' b D := by
  obtain ⟨F,_,_,b,q⟩ := h.sew_twirl k
  exact ⟨_,b,q⟩

end Bindings

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
