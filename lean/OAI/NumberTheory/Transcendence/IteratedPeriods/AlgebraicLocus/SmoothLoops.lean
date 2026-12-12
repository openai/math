module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.LocusPaths
public import OAI.NumberTheory.Transcendence.IteratedPeriods.SmoothLocusMonodromy
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Loops on smooth opens

A smooth open is a union of smooth chart neighborhoods. Inclusions between
such opens induce surjections on fundamental groups.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicLocus

open Set Topology MvPolynomial

variable {X : Type} [TopologicalSpace X] {op : Set X → Prop} {F : CF}

/-- Open piece in affine coordinates. -/
structure Window (c : Set (AffineLocusChart F op)) (x : X) where
  chart : AffineLocusChart F op
  chart_mem : chart ∈ c
  point : chart.dom
  loc : chart.eval point = x
  U : Set (chart.I → ℂ)
  smooth : SmoothOpen F point.val U

variable {c : Set (AffineLocusChart F op)} {x : X} {S T : Set X}

namespace Window

variable (w : Window c x)

def coord (z : w.U) : w.chart.dom :=
  ⟨z.val, ((w.chart.pullback_locusOfOpens _).ge (w.smooth.subset z.property)).choose⟩

def map : C(w.U, X) :=
  ⟨w.chart.eval ∘ w.coord, w.chart.emb.continuous.comp
    (continuous_subtype_val.subtype_mk _)⟩

def base : w.U := ⟨w.point.val, w.smooth.mem⟩

theorem map_base : w.map w.base = x := w.loc

theorem map_val (z : w.U) :
    ∃ h : z.val ∈ w.chart.dom, w.map z = w.chart.eval ⟨z.val, h⟩ := ⟨_,rfl⟩

theorem locus_sub : range w.map ⊆ locusOfOpens op x := by
  rintro _ ⟨z, rfl⟩
  have l := ((w.chart.pullback_locusOfOpens _).ge (w.smooth.subset z.property)).choose_spec
  exact (congrArg (locusOfOpens op) w.loc).le l

theorem embedding : IsEmbedding ⇑w.map :=
  w.chart.emb.isEmbedding.comp
    (IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal)

theorem cut (z : w.U) :
    ∃ A, op A ∧ IsOpen A ∧ w.map z ∈ A ∧ A ∩ locusOfOpens op x ⊆ range w.map := by
  obtain ⟨p, hz, sub, -⟩ := w.smooth.cover z z.property
  refine ⟨_, w.chart.send p, w.chart.emb.isOpenMap _ ?_,
    ⟨w.coord z, hz.2, rfl⟩, ?_⟩
  · have C : Continuous (fun z => aeval (S₁ := ℂ) z p) :=
      continuous_iff_continuousAt.mpr fun _ =>
        (AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (analyticAt_pi_iff.mp analyticAt_id) p).continuousAt
    exact isOpen_ne_fun (C.comp continuous_subtype_val) continuous_const
  · rintro _ ⟨⟨y, hy, rfl⟩, l⟩
    have hy' : y.val ∈ algLocus F w.point.val :=
      (w.chart.pullback_locusOfOpens _).le ⟨y.property, by rwa [w.loc]⟩
    exact ⟨⟨y.val, sub ⟨hy', hy⟩⟩, rfl⟩

end Window

/-- Union of smooth opens in affine charts. -/
structure UnionSmooth (c : Set (AffineLocusChart F op)) (x : X) (S : Set X) : Prop where
  mem : x ∈ S
  local_piece : ∀ y ∈ S, ∃ w : Window c x, y ∈ range w.map ∧ range w.map ⊆ S

theorem Window.one (w : Window c x) : UnionSmooth c x (range w.map) :=
  ⟨⟨_, w.map_base⟩, fun _ h => ⟨w,h,le_rfl⟩⟩

theorem SmoothLocusOpen.to_union (h : SmoothLocusOpen c x S) : UnionSmooth c x S := by
  refine ⟨h.mem, fun y hy => ?_⟩
  obtain ⟨D, d, z, rfl⟩ := h.covers y
  obtain ⟨a, ha⟩ := D.mem_range_of_mem_locusOfOpens (h.subset hy)
  refine ⟨⟨D,d,a,ha,_,h.smooth D d a ha⟩, ⟨⟨_, z.property, hy⟩, rfl⟩, ?_⟩
  rintro _ ⟨b,rfl⟩
  exact b.property.choose_spec

namespace UnionSmooth

theorem union (h : UnionSmooth c x S) (k : UnionSmooth c x T) :
    UnionSmooth c x (S ∪ T) := by
  refine ⟨.inl h.mem, ?_⟩
  rintro y (hy | hy)
  · obtain ⟨w, hy, hs⟩ := h.local_piece y hy
    exact ⟨w, hy, hs.trans subset_union_left⟩
  · obtain ⟨w, hy, hs⟩ := k.local_piece y hy
    exact ⟨w, hy, hs.trans subset_union_right⟩

theorem sub (h : UnionSmooth c x S) : S ⊆ locusOfOpens op x := by
  intro y hy
  obtain ⟨w, hy, -⟩ := h.local_piece y hy
  exact w.locus_sub hy

theorem cut (h : UnionSmooth c x S) {y} (hy : y ∈ S) :
    ∃ A, op A ∧ IsOpen A ∧ y ∈ A ∧ A ∩ locusOfOpens op x ⊆ S := by
  obtain ⟨w, ⟨z, rfl⟩, hs⟩ := h.local_piece y hy
  obtain ⟨A,r,o,m,k⟩ := w.cut z
  exact ⟨A,r,o,m,k.trans hs⟩

theorem isOpen (h : UnionSmooth c x S) (k : UnionSmooth c x T) :
    IsOpen ((Subtype.val : T → X) ⁻¹' S) := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  obtain ⟨_, -, o, m, hs⟩ := h.cut hy
  exact Filter.mem_of_superset ((continuous_subtype_val.tendsto y) (o.mem_nhds m))
    (fun z hz => hs ⟨hz,k.sub z.property⟩)

def lift (w : Window c x) (hw : range w.map ⊆ T) : C(w.U, T) :=
  ⟨fun z => ⟨w.map z, hw (mem_range_self _)⟩, w.map.continuous.subtype_mk _⟩

theorem range_lift (w : Window c x) (hw : range w.map ⊆ T) :
    range (lift w hw) = Subtype.val ⁻¹' range w.map := by
  ext
  exact ⟨by rintro ⟨z,rfl⟩; exact mem_range_self z,
    by rintro ⟨z,hz⟩; exact ⟨z,Subtype.ext hz⟩⟩

theorem emb_lift (k : UnionSmooth c x T) (w : Window c x) (hw : range w.map ⊆ T) :
    IsOpenEmbedding ⇑(lift w hw) :=
  ⟨IsEmbedding.subtypeVal.of_comp_iff.mp w.embedding, by rw [range_lift]; exact w.one.isOpen k⟩

theorem route (h : UnionSmooth c x S) (k : UnionSmooth c x T) (y : T) :
    OAI.Analysis.HasAnalyticAvoidanceAt (Subtype.val ⁻¹' S) y := by
  obtain ⟨w, hy, hs⟩ := k.local_piece y y.property
  obtain ⟨v, rfl⟩ := (range_lift w hs).ge hy
  apply OAI.Analysis.HasAnalyticAvoidanceAt.of_openEmbedding (k.emb_lift w hs)
  apply w.smooth.hasLocalAnalyticRetractions.analyticAvoidanceAt
  intro z hz
  obtain ⟨A,r,-,m,u⟩ := h.cut (y := w.map z) hz
  obtain ⟨p, hp, c⟩ := w.chart.pull r (w.coord z) m
  refine ⟨fun y => aeval y p,
    fun _ _ => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p,
    hp, fun a ha => ?_⟩
  by_contra n
  exact ha (u ⟨c (a := w.coord a) n,w.locus_sub (mem_range_self _)⟩)

theorem loop_surjective (h : UnionSmooth c x S) (k : UnionSmooth c x T)
    (sub : S ⊆ T) (y : S) :
    Function.Surjective (FundamentalGroup.map (.inclusion sub) y) := by
  have e : range (ContinuousMap.inclusion sub) = Subtype.val ⁻¹' S := by
    ext z
    exact ⟨by rintro ⟨a,rfl⟩; exact a.property, fun hz => ⟨⟨_, hz⟩, rfl⟩⟩
  have emb : IsOpenEmbedding ⇑(ContinuousMap.inclusion sub) :=
    ⟨IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal, by rw [e]; exact h.isOpen k⟩
  exact OAI.Analysis.fundamentalGroup_map_surjective_of_analyticAvoidance _ emb (by rw [e]; exact h.route k) y

theorem loop_surjective_lift (k : UnionSmooth c x T) (w : Window c x) (hw : range w.map ⊆ T)
    (y : w.U) :
    Function.Surjective (FundamentalGroup.map (lift w hw) y) :=
  OAI.Analysis.fundamentalGroup_map_surjective_of_analyticAvoidance _ (k.emb_lift w hw) (by rw [range_lift]; exact w.one.route k) y

def actions {G : Type} (ρ : FundamentalGroup X x → G) (m : x ∈ S) : Set G :=
  range (ρ ∘ FundamentalGroup.mapOfEq (⟨_, continuous_subtype_val⟩ : C(S,X))
    (x := ⟨x,m⟩) rfl)

theorem range_comp_subset {Y G : Type} [TopologicalSpace Y]
    (ρ : FundamentalGroup X x → G) (m : x ∈ S) (f : C(Y,S)) (y : Y)
    (e : (f y).val = x) (s : Function.Surjective (FundamentalGroup.map f y)) :
    range (ρ ∘ FundamentalGroup.mapOfEq
      ((⟨_, continuous_subtype_val⟩ : C(S,X)).comp f) e) = actions ρ m := by
  subst x
  let a : C(S,X) := ⟨_, continuous_subtype_val⟩
  let g := ρ ∘ FundamentalGroup.mapOfEq a (x := f y) rfl
  have eq : ρ ∘ FundamentalGroup.mapOfEq (a.comp f) (x := y) rfl =
      g ∘ FundamentalGroup.map f y := by
    funext p
    simp only [g, Function.comp_apply, FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.map_comp]
    rfl
  refine (congrArg range eq).trans ?_
  rw [range_comp, s.range_eq, image_univ]
  rfl

theorem actions_eq_of_sub (h : UnionSmooth c x S) (k : UnionSmooth c x T) (sub : S ⊆ T)
    {G : Type} (ρ : FundamentalGroup X x → G) :
    actions ρ h.mem = actions ρ k.mem := by
  rw [← range_comp_subset ρ k.mem _ ⟨x,h.mem⟩ rfl (h.loop_surjective k sub _)]
  rfl

theorem actions_eq (h : UnionSmooth c x S) (k : UnionSmooth c x T)
    {G : Type} (ρ : FundamentalGroup X x → G) :
    actions ρ h.mem = actions ρ k.mem :=
  (h.actions_eq_of_sub (h.union k) subset_union_left ρ).trans
    (k.actions_eq_of_sub (h.union k) subset_union_right ρ).symm

/-- Image of any loop action restricted to a global smooth open of the
locus, computed using the chosen smooth open in an affine chart. -/
theorem actions_window (h : UnionSmooth c x S)
    (w : Window c x) {G : Type} (ρ : FundamentalGroup X x → G) :
    actions ρ h.mem = range (ρ ∘ FundamentalGroup.mapOfEq w.map w.map_base) :=
  (h.actions_eq w.one ρ).trans
    (range_comp_subset ρ w.one.mem (lift w le_rfl) w.base w.map_base
      (w.one.loop_surjective_lift w le_rfl _)).symm

end UnionSmooth
end OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicLocus
