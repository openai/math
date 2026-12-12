import Mathlib.Topology.Metrizable.Urysohn
import OAI.Topology.Shrinking.RelativeApproximation

/-!
A relative near-homeomorphism can be uniformly approximated by homeomorphisms agreeing with it
on prescribed fibers. We prove Bing's shrinking criterion and apply it to null decompositions.
-/

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Metric Filter

noncomputable section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {K : Set Y}

/-- Uniform approximation by homeomorphisms agreeing with `f` over `K`. -/
def IsRelativeNearHomeomorph (f : X → Y) (K : Set Y) : Prop := ∀ ε > 0, ∃ h : X ≃ₜ Y,
  (∀ x, f x ∈ K → h x = f x) ∧ ∀ x, dist (f x) (h x) < ε

variable [CompactSpace X] [CompactSpace Y] {bX : Set X} {bY : Set Y} {n : ℕ}

omit [MetricSpace Y] [CompactSpace Y] in
private theorem multipleValues_id : multipleValues (id : Y → Y) = ∅ := by
  ext x; simp [multipleValues]

private def idProjection : BoundaryProjection bY bY where
  q := id
  surj := surjective_id
  cont := continuous_id
  preimage_boundary := rfl
  boundary_regular := by rw [multipleValues_id]; simp
  nullFibers ε h := finite_empty.subset ((largeFibers_subset h).trans (subset_of_eq multipleValues_id))
  nowhereDense := by rw [multipleValues_id]; exact isNowhereDense_empty

/-- Approximate a boundary projection between cells relative to a closed set of regular values.
-/
theorem ball_to_ball (v : Cell.IsCell n univ bX) (w : Cell.IsCell n univ bY)
    (p : BoundaryProjection bX bY) (c : IsClosed K)
    (t : Disjoint (multipleValues p.q) K) : IsRelativeNearHomeomorph p.q K := by
  let L := bY ∪ K
  have d : IsClosed L := w.compact_boundary.isClosed.union c
  have h : Disjoint L (multipleValues p.q) := disjoint_sup_left.mpr ⟨p.boundary_regular, t.symm⟩
  let q :=
    CompactGraph.ofContinuousOn ((d.preimage p.cont).isCompact) p.q p.cont.continuousOn
      (image_preimage_eq L p.surj)
    (fun x t y b v => Classical.byContradiction (fun e => disjoint_left.mp h (show p.q x ∈ L from t)
      ⟨x, y, rfl, v.symm, e⟩))
  let D : Comparison bX bY bY := {
    left := p
    right := idProjection
    fixedSet := L
    boundary_subset := subset_union_left
    closed_fixedSet := d
    regular_left := h.mono_left d.frontier_subset
    regular_right := by change Disjoint _ (multipleValues id); rw [multipleValues_id]; simp
    separate_left := fun x _ _ => by change x ∉ closure (multipleValues id); rw [multipleValues_id]; simp
    separate_right := fun x _ h => by change x∈multipleValues id at h; rw [multipleValues_id] at h; exact (notMem_empty x h).elim
    fixedGraph := q
    commutes := fun x y v => (CompactGraph.ofContinuousOn_rel.mp (show q.rel x y from v)).2 }
  intro ε b
  let N := {z : X × Y | dist (p.q z.1) z.2 < ε}
  obtain ⟨r, k, e⟩ :=
    D.approximate_by_homeo w (V := N) (isOpen_lt ((p.cont.comp continuous_fst).dist continuous_snd)
    continuous_const) (fun z v => by
    change dist _ _ < _; rw [show p.q z.1 = z.2 from D.projections_eq v, dist_self]; exact b) v w
  let f := ((Homeomorph.Set.univ _).symm.trans r.map).trans (Homeomorph.Set.univ _)
  have i (x : X) : r.rel x (f x) := r.rel_map ⟨x, mem_univ _⟩
  exact ⟨f, fun x v => r.right_unique (i x)
      (k.maps (show q.rel x _ from CompactGraph.ofContinuousOn_rel.mpr
    ⟨Or.inr v, rfl⟩)), fun x => e (show (x, f x) ∈ _ from i x)⟩

end

end OAI.Topology.Shrinking

namespace OAI.Topology

open Set Function _root_.Topology TopologicalSpace Metric Filter

noncomputable section

namespace Shrinking
variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
 {A B R : Set Y} {n : ℕ}

omit [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y] in
private lemma eq_of_regular_value {f : X→Y} {x y} (h : f x = f y) (k : f x ∉ multipleValues f) :
    x = y :=
  Classical.byContradiction fun e => k ⟨x, y, rfl, h.symm, e⟩

omit [CompactSpace Y] in

/-- Relative approximation when all nontrivial fibers lie over a cell whose preimage is also a
cell. -/
theorem nearHomeomorph_of_cells (f : X → Y) (d : Surjective f) (c : Continuous f)
    (p : HasNullFibers f) (v : IsNowhereDense (multipleValues f))
    (H : IsClosed R) (a : Aᶜ ⊆ R) (b : B ⊆ R) (u : Disjoint (multipleValues f) R)
    (x : Cell.IsCell n (f ⁻¹' A) (f ⁻¹' B)) (y : Cell.IsCell n A B) :
      IsRelativeNearHomeomorph f R := by
  let s : Set X := f ⁻¹' A
  let l : s→A := Set.MapsTo.restrict f s A (mapsTo_preimage ..)
  let := isCompact_iff_compactSpace.mp x.compact; let := isCompact_iff_compactSpace.mp y.compact
  have w : Surjective l := by
    rintro ⟨x, a⟩; obtain ⟨z, rfl⟩ := d x; exact ⟨⟨z, a⟩, rfl⟩
  have j : Subtype.val '' multipleValues l ⊆ multipleValues f := by
    rintro _ ⟨u, ⟨x, y, k, H, e⟩, rfl⟩
    exact ⟨_, _, (show f x.val = u.val from congrArg Subtype.val k),
      (show f y.val = u.val from congrArg Subtype.val H), mt Subtype.ext e⟩

  have J : IsNowhereDense (multipleValues l) := by
    rw [isNowhereDense_iff_forall_notMem_nhds]
    intro z t k
    have m := j (mem_image_of_mem Subtype.val t)
    have e : closure (multipleValues f) ∉ 𝓝 z.val :=
      isNowhereDense_iff_forall_notMem_nhds.mp v z.val m
    have o : A ∈ 𝓝 z.val := mem_of_superset (H.isOpen_compl.mem_nhds (disjoint_left.mp u m))
      (by simpa using compl_subset_compl.mpr a)
    apply e
    have g : Subtype.val '' closure (multipleValues l) ∈ 𝓝 z.val := by
      rw [← nhdsWithin_eq_nhds.mpr o, ← map_nhds_subtype_val]; exact image_mem_map k
    exact mem_of_superset g ((image_closure_subset_closure_image continuous_subtype_val).trans
        (closure_mono j))
  let R' : Set A := Subtype.val ⁻¹' R
  have D : Disjoint (multipleValues l) R' := disjoint_left.mpr (fun x t i => disjoint_left.mp u
    (j (mem_image_of_mem Subtype.val t)) i)
  let T' :
      BoundaryProjection ((Subtype.val : s → X) ⁻¹' (f ⁻¹' B)) ((Subtype.val : A → Y) ⁻¹' B) := {
    q := l
    cont := (c.comp continuous_subtype_val).subtype_mk _
    surj := w
    preimage_boundary := rfl
    nowhereDense := J
    boundary_regular := D.symm.mono_left (preimage_mono b)
    nullFibers ε h := by
      refine Finite.subset ((p ε h).preimage Subtype.val_injective.injOn) ?_
      rintro y ⟨x, a, b, r, k⟩
      exact ⟨x.val, a.val, congrArg Subtype.val b, congrArg Subtype.val r, k⟩ }
  intro ε g
  obtain ⟨h, v, r⟩ :=
    ball_to_ball x.subtype y.subtype T' (K := R') (H.preimage continuous_subtype_val) D ε g
  let e : CompactGraph s A :=
    CompactGraph.ofImages (isCompact_univ (X:=↥s)) Subtype.val (Subtype.val ∘
        h) continuous_subtype_val.continuousOn
    (continuous_subtype_val.comp h.continuous).continuousOn (by simp)
    (by rw [image_comp, image_univ, h.surjective.range_eq]; simp) (fun _ _ _ _ =>
      Subtype.val_injective.eq_iff.trans (Subtype.val_injective.comp h.injective).eq_iff.symm)
  let k :=
    CompactGraph.ofContinuousOn ((H.preimage c).isCompact) f c.continuousOn (image_preimage_eq R d)
      (fun x t y _ h =>
    eq_of_regular_value h (disjoint_right.mp u t))
  have i (x : X) (y : Y) (w : e.rel x y) : f x ∈ R ∨ y ∈ R → f x = y := by
    rintro z; obtain ⟨u, t, rfl, rfl⟩ := w
    change f (↑u) = (h u).val
    rcases z with z|z; exact (congrArg Subtype.val (v u z)).symm
    obtain ⟨x, r⟩ := T'.surj (h u)
    obtain rfl : x = u := h.injective ((v _ (r.symm ▸ (show h u ∈ R' from z))).trans r)
    exact congrArg Subtype.val r
  have d0 : e.Agrees k := by
    intro x y z w t u
    obtain ⟨h, rfl⟩ := CompactGraph.ofContinuousOn_rel.mp u
    constructor
    · rintro rfl; exact (i _ _ t (Or.inl h)).symm
    rintro rfl
    obtain g : f x = f z := i _ _ t (Or.inr h)
    apply Eq.symm; exact eq_of_regular_value g.symm (disjoint_right.mp (show Disjoint _ _ from ‹Disjoint (multipleValues f) R›) h)
  have T : A ∪ R = univ := eq_univ_of_forall (fun x => or_iff_not_imp_left.mpr (fun d => a d))
  let b :=
    (e.paste k d0).cast (show s ∪ _ = univ from (preimage_union ..).symm.trans
        (T.symm ▸ preimage_univ)) T
  let B := ((Homeomorph.Set.univ _).symm.trans b.map).trans (Homeomorph.Set.univ _)
  refine ⟨B, fun u h => b.map_eq (x := ⟨u, mem_univ _⟩) (Or.inr (show k.rel u (f u) from
    CompactGraph.ofContinuousOn_rel.mpr ⟨h, rfl⟩)), fun x => ?_⟩
  rcases (show (e.paste k d0).rel x (B x) from b.rel_map ⟨x,mem_univ _⟩) with j|q
  · obtain ⟨v, t, f, l⟩ := j
    rw [← l, ← f]; exact r v
  rw [(CompactGraph.ofContinuousOn_rel.mp q).2, dist_self]; exact g

end Shrinking

end

end OAI.Topology

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    {K : Set Y} {f : X → Y}

private theorem uniform_graph_nhds {f : X → Y} (v : Continuous f) {N : Set (X × Y)} (o : IsOpen N)
    (h : ∀ x, (x, f x) ∈ N) : ∃ ε > (0 : ℝ), ∀ x y, dist (f x) y < ε → (x, y) ∈ N := by
  let g (y : X × Y) := dist (f y.1) y.2
  have H : 0 ∉ g '' Nᶜ := by
    rintro ⟨⟨x, y⟩, t, r⟩; exact t (dist_eq_zero.mp (show dist (f x) y = 0 from r) ▸ h x)
  obtain ⟨ε, b, t⟩ := Metric.mem_nhds_iff.mp
    ((o.isClosed_compl.isCompact.image (show Continuous g from by unfold g; fun_prop)).isClosed.isOpen_compl.mem_nhds
    (x := 0) H)
  refine ⟨ε, b, fun x y u => ?_⟩
  by_contra d
  apply t (a := g (x, y)) _ ⟨(x, y), d, rfl⟩
  simpa [g] using u

/-- Bing's shrinking criterion relative to the preimage of `K`. -/
def BingCriterion (f : X → Y) (K : Set Y) : Prop :=
  ∀ ε > 0, ∃ p : X ≃ₜ X, (∀ x, f x ∈ K → p x = x) ∧ (∀ x, dist (f x) (f (p x)) < ε) ∧
    ∀ x y, f x = f y → dist (p x) (p y) < ε

theorem BingCriterion.nearHomeomorph (s : Surjective f) (c : Continuous f) (p : BingCriterion f K) :
    IsRelativeNearHomeomorph f K := by
  let S : Set (X × Y) := {z | z.2 = f z.1 ∧ z.2 ∈ K}
  let B := {e : X ≃ₜ X // ∀ x, f x ∈ K → e x = x}
  let T : B := ⟨Homeomorph.refl _, fun _ _ => rfl⟩
  let R (v : B) : Set (X × Y) := {z | f (v.val z.1) = z.2}
  intro ε b
  let V := {z : X × Y | dist (f z.1) z.2 < ε}
  suffices D : ∃ r : CompactGraph (univ : Set X) (univ : Set Y), S ⊆ r.graph ∧ r.graph ⊆ V by
    obtain ⟨v, h, k⟩ := D
    refine ⟨((Homeomorph.Set.univ _).symm.trans v.map).trans (Homeomorph.Set.univ _), fun x t => ?_,
        ?_⟩
    · exact v.map_eq (x := ⟨x, mem_univ _⟩) (show v.rel x (f x) from
        h (show (x, f x) ∈ S from ⟨rfl, t⟩))
    · exact fun x => k (a := (x, _)) (v.rel_map ⟨x, mem_univ _⟩)
  refine relation_limit (K := S) (U := V) (R := R) (s := T)
    (fun v => isClosed_eq (c.comp (v.val.continuous.comp continuous_fst)) continuous_snd)
    (fun i x => ⟨f (i.val x), rfl⟩) (fun i y => (s.comp i.val.surjective) y)
    (fun i x h => by rcases x with ⟨x,y⟩; obtain ⟨v,g⟩ := h; obtain rfl : y = f x := v
                     change f (i.val x) = _; rw [i.prop x g])
    (isOpen_lt ((c.comp continuous_fst).dist continuous_snd) continuous_const)
    (fun x h => by obtain ⟨x, y⟩ := x; obtain rfl : y = f x := Eq.symm h; simpa [V] using b)
    ?left ?right
  case right =>
    intro ε b i N o k
    refine ⟨i, k, fun x y v u z => ?_⟩
    have h : x = y := (show f (i.val v) = x from u).symm.trans z
    simpa [h] using b
  case left =>
    intro ε b i N o k
    obtain ⟨w, g, m⟩ :=
      uniform_graph_nhds (c.comp i.val.continuous) o (fun x => k (show (x, _) ∈ R i from rfl))
    obtain ⟨r, a, r'⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous i.val.symm.continuous) ε b
    obtain ⟨u, v, K, h⟩ := p (min r w) (lt_min a g)
    let j : B := ⟨i.val.trans u.symm, fun x t => by
      rw [Homeomorph.trans_apply, i.prop x t, u.symm_apply_eq.mpr]; exact (v x t).symm⟩
    refine ⟨j, ?_, ?_⟩
    · rintro ⟨x, y⟩ k; apply m
      obtain rfl : y = f (u.symm (i.val x)) := Eq.symm k
      change dist (f (i.val x)) (f (u.symm (i.val x))) < _
      simpa [dist_comm] using (K (u.symm (i.val x))).trans_le (min_le_right ..)
    intro x y z v t
    replace h := (h _ _ (show f (u.symm (i.val x)) = f (u.symm (i.val y)) from
      (show f (j.val x) = z from v).trans (Eq.symm t))).trans_le (min_le_left ..)
    simpa using r' h

end

end OAI.Topology.Shrinking

namespace OAI.Topology.Shrinking

/-! Null collections and shrinking. -/
open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section

variable {X Y Z ι : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
 {f : X → Y} {A B U : Set X} {C : Set (Set X)} {h : X → X}

def SmallImage (δ : ℝ) (f : X → Y) (A : Set X) := ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) < δ

def SmallOrFixed (δ : ℝ) (f : X → X) (A : Set X) := SmallImage δ f A ∨ EqOn f id A

structure AvoidingFamily (A : Set X) (S : Set (Set X)) : Prop where
  compact (u) : u ∈ S → IsCompact u
  disjoint (u) : u ∈ S → Disjoint u A
  null (δ : ℝ) : 0 < δ → {u | u∈S ∧ ¬SmallImage δ id u}.Finite

namespace AvoidingFamily
variable (a : AvoidingFamily A C) {f g : X → X} {δ : ℝ}

include a in

theorem exists_small_nhds (d : 0 < δ) (u : U ∈ 𝓝ˢ A) : ∃ V ∈ 𝓝ˢ A, IsOpen V ∧ V ⊆ U ∧
    ∀ u ∈ C, ¬Disjoint V u → SmallImage δ id u := by
  let V := (⋃ v ∈ {u : Set X | u∈C ∧ ¬SmallImage δ id u}, v)ᶜ
  have h : IsOpen V :=
    ((a.null δ d).isCompact_biUnion (fun i h => a.compact _ h.1)).isClosed.isOpen_compl
  have i : A ⊆ V := by
    rintro x z v; obtain ⟨u, i⟩ := mem_iUnion.mp v; obtain ⟨b, q⟩ := mem_iUnion.mp i
    exact disjoint_left.mp (a.disjoint u b.1) q z
  refine ⟨V ∩ interior U, inter_mem (h.mem_nhdsSet.mpr i) (isOpen_interior.mem_nhdsSet.mpr
        (subset_interior_iff_mem_nhdsSet.mpr u)),
    h.inter isOpen_interior, inter_subset_right.trans interior_subset, fun s k g => ?_⟩
  by_contra n
  exact g (disjoint_left.mpr (fun x t u => t.1 (mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨⟨k, n⟩, u⟩⟩)))

end AvoidingFamily

/-- A quotient map that identifies the points of `A` and has no other nontrivial fibers. -/
structure Collapses (A : Set X) (f : X → Y) : Prop where
  cont : Continuous f
  surj : Surjective f
  fibers (x y : X) : f x = f y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)

def ApproximableOn (U : Set X) (f : X → X) := ∀ ε > (0 : ℝ), ∃ p : X ≃ₜ X,
  EqOn p id Uᶜ ∧ ∀ x, dist (p x) (f x) < ε

def Shrinkable (A : Set X) : Prop := ∀ (C : Set (Set X)), AvoidingFamily A C →
  ∀ U, U ∈ 𝓝ˢ A → ∀ ε > 0, ∃ p : X ≃ₜ X,
    EqOn p id Uᶜ ∧ SmallImage ε p A ∧ ∀ u ∈ C, SmallOrFixed ε p u

def Collapsible (A : Set X) : Prop := ∀ (C : Set (Set X)), AvoidingFamily A C → ∀ U, U ∈ 𝓝ˢ A →
  ∀ ε > 0, ∃ f : X → X,
    Collapses A f ∧ ApproximableOn U f ∧ EqOn f id Uᶜ ∧ ∀ u ∈ C, SmallOrFixed ε f u

lemma Collapsible.shrinkable (p : Collapsible A) : Shrinkable A := by
  intro C h U u ε v; let t := ε/3
  have s : 0 < t := by unfold t; linarith
  obtain ⟨V, V0, -, c, d⟩ := h.exists_small_nhds s u
  obtain ⟨f, k, e, l, m⟩ := p C h V V0 t s
  obtain ⟨g, b, r⟩ := e t s
  have H (u : Set X) (d : SmallImage t f u) : SmallImage ε g u := fun x h y k => by
    have l := dist_triangle_right (g x) (g y) (f x); have i := dist_triangle_right (g y) (f x) (f y)
    have a := r x; have b := r y; have c := d x h y k; dsimp only [t] at *; linarith
  refine ⟨g, b.mono (compl_subset_compl.mpr c), H _ (fun x h y k' => ?_), fun x q => ?_⟩
  · rw [(k.fibers x y).mpr (Or.inr ⟨h, k'⟩), dist_self]; exact s
  by_cases w : Disjoint V x; exact Or.inr (b.mono fun y v => (disjoint_right.mp w v))
  refine Or.inl (H _ ((m _ q).elim id (fun e => fun y v z u => ?_)))
  rw [e v, e u]; exact d _ q w y v z u

variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z]

omit [CompactSpace X] in
private lemma paste_disjoint {p : ι → (X ≃ₜ X)} [Finite ι] {U : ι → Set X}
    (h : Pairwise (Disjoint on U))
    (b : ∀ i, EqOn (p i) id (U i)ᶜ) : ∃ q : X ≃ₜ X, EqOn q id (⋃ i, U i)ᶜ ∧ ∀ i,
      EqOn q (p i) (U i) := by
  classical
  have H (S : Finset ι) :
      ∃ q : X ≃ₜ X, EqOn q id (⋃ i ∈ S, U i)ᶜ ∧ ∀ i ∈ S, EqOn q (p i) (U i) := by
    induction S using Finset.induction with
    | empty => exact ⟨Homeomorph.refl _, fun x _ => rfl, by simp⟩
    | insert i s e t =>
      obtain ⟨q, k, d⟩ := t
      refine ⟨q.trans (p i), fun x a => ?_, fun j u x a => ?_⟩
      · rw [Homeomorph.trans_apply, k (show x ∉ ⋃ j ∈ s, U j from ?_)]
        · exact b i (show x ∉ U i from fun t => a (mem_iUnion.mpr ⟨i,
            mem_iUnion.mpr ⟨Finset.mem_insert_self i s, t⟩⟩))
        intro n; apply a; obtain ⟨j, t⟩ := mem_iUnion.mp n; obtain ⟨v, z⟩ := mem_iUnion.mp t
        exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_insert_of_mem v, z⟩⟩
      rcases Finset.mem_insert.mp u with rfl|u
      · rw [Homeomorph.trans_apply, k (show x ∉ ⋃ j ∈ s, U j from ?_)]; rfl
        intro t; obtain ⟨u, t⟩ := mem_iUnion.mp t; obtain ⟨v, z⟩ := mem_iUnion.mp t
        exact disjoint_left.mp (h (show j ≠ u by rintro rfl; contradiction)) a z
      rw [Homeomorph.trans_apply, d j u a]; apply b; intro t
      exact disjoint_left.mp (h (show i ≠ j by rintro rfl; contradiction)) t
        ((preserves_support (p j) (b j) _).mpr a)
  cases nonempty_fintype ι
  simpa using H Finset.univ

omit [CompactSpace Y] in
private lemma avoidingFamily_other_fibers (c : HasNullFibers f) (v : Continuous f) (y : Y) :
    AvoidingFamily (f ⁻¹' {y}) ((fun z : Y => f ⁻¹' {z}) '' {y}ᶜ) := by
  let b (z : Y) := f ⁻¹' {z}
  constructor
  · rintro x ⟨z, f, rfl⟩; exact (isClosed_singleton.preimage v).isCompact
  · rintro x ⟨z, u, rfl⟩; refine disjoint_left.mpr (fun a h k => ?_); exact u ((show f _ = z from h).symm.trans k)
  intro δ h
  refine Finite.subset ((c δ h).image b) ?_
  rintro a ⟨⟨z, i, rfl⟩, n⟩
  refine ⟨z, ?_, rfl⟩
  by_contra! m; apply n; exact fun x a y b => lt_of_not_ge (fun h => m ⟨x, y, a, b, h⟩)

/-- A null family of shrinkable fibers gives relative approximation over any closed set of
regular values. -/
theorem nearHomeomorph_of_shrinkable_fibers (c : HasNullFibers f) (v : Continuous f)
    (s : Surjective f)
    (p : ∀ y ∈ multipleValues f, Shrinkable (f ⁻¹' {y}))
    {K : Set Y} (k : IsClosed K) (h : Disjoint (multipleValues f) K) :
      IsRelativeNearHomeomorph f K := by
  apply BingCriterion.nearHomeomorph s v; intro ε e
  let Z : Set Y := largeFibers f ε
  have z : Z.Finite := c _ e
  obtain ⟨U, H, L⟩ := z.t2_separation
  let N (y : Z) := (ball y.val (ε/2) ∩ Kᶜ) ∩ U y.val
  have b (y : Z) : IsOpen (N y) := (isOpen_ball.inter k.isOpen_compl).inter (H _).2
  have W (y : Z) : y.val ∈ N y :=
    ⟨⟨mem_ball_self (half_pos e), disjoint_left.mp h (largeFibers_subset e y.prop)⟩, (H _).1⟩
  choose q a T r using fun y : Z => p y.val (largeFibers_subset e y.prop) _ (avoidingFamily_other_fibers c v _) (f ⁻¹' N y)
    (((b y).preimage v).mem_nhdsSet.mpr (preimage_mono (singleton_subset_iff.mpr (W y)))) ε e
  have R : Pairwise (Disjoint on N) :=
    fun i j h => Disjoint.mono inter_subset_right inter_subset_right
      (L i.prop j.prop (mt Subtype.ext h))
  have : Finite ↥Z := z
  obtain ⟨Q, S, c⟩ :=
    paste_disjoint (p := q) (U := fun y : Z => f ⁻¹' N y) (fun _ _ h => Disjoint.preimage _ (R h)) a
  refine ⟨Q, fun x h => ?_, fun x => ?_, fun x y e' => ?_⟩
  · exact S (show x ∉ ⋃ z, _ from fun m => by
      obtain ⟨z, f⟩ := mem_iUnion.mp m; exact f.1.2 h)
  · by_cases b : x ∈ ⋃ z, f ⁻¹' N z
    · obtain ⟨i, t⟩ := mem_iUnion.mp b; rw [c i t]
      have a : f (q i x) ∈ N i := (preserves_support (q i) (a i) _).mpr t
      have d := (show dist (f x) i.val < ε/2 from t.1.1)
      have u := (show dist (f (q i x)) i.val < ε/2 from a.1.1)
      linarith [dist_triangle_right (f x) (f (q i x)) i.val]
    rw [S b]; simpa using e
  by_cases rF : f y ∈ Z
  · let i : Z := ⟨_, rF⟩
    rw [c i (show f x ∈ N i from e'.symm ▸ (W i : f y ∈ N i)), c i (W i)]; exact T i x e' y rfl
  have o : dist x y < ε := lt_of_not_ge (fun k => rF ⟨x, y, e', rfl, k⟩)
  by_cases u : ∃ i, f y ∈ N i
  · obtain ⟨i, u⟩ := u; rw [c i (show f x ∈ N i from e'.symm ▸ u), c i u]
    have k : f y ∈ ({i.val}ᶜ : Set Y) := fun t => rF ((mem_singleton_iff.mp t).symm ▸ i.prop)
    rcases r i _ (mem_image_of_mem _ k) with m|m
    · exact m x e' y rfl
    rw [m (show x ∈ f ⁻¹' {f y} from e'), m (show y ∈ f ⁻¹' {f y} from rfl)]; exact o
  have t (v) (b : f v = f y) : v ∉ ⋃ z, f ⁻¹' N z := fun w => by
    obtain ⟨v', a⟩ := mem_iUnion.mp w; exact u ⟨v', b ▸ (show f v ∈ N v' from a)⟩
  rw [S (t _ e'), S (t _ rfl)]; exact o

end

end OAI.Topology.Shrinking

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section
variable {X Y : Type*} {ι : Type*}

section metric
variable {Z : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {q : Z → Y}

-- Closed map from compact domain, no openness.
private theorem secondCountable_quotient [SecondCountableTopology Z] [CompactSpace Z] [T2Space Y]
    (v : Continuous q)
    (s : Surjective q) : SecondCountableTopology Y := by
  classical
  have h := v.isClosedMap
  let U := countableBasis Z
  let G (a : Finset U) := ⋃ i ∈ a, i.val
  let f (a : Finset U) := (q '' (G a)ᶜ)ᶜ
  apply IsTopologicalBasis.secondCountableTopology (b := range f) _ (countable_range f)
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro u ⟨a, rfl⟩; apply (h _ _).isOpen_compl; exact (isOpen_biUnion
      (fun i (_ : i ∈ a) => (isBasis_countableBasis Z).isOpen i.prop)).isClosed_compl
  intro x N m k
  let K := q ⁻¹' {x}
  choose w u i b using fun y (d : y ∈ K) => (isBasis_countableBasis Z).mem_nhds_iff.mp
    ((k.preimage v).mem_nhds (show q y ∈ N from (show q y = x from d).symm ▸ m))
  let g (y : K) : U := ⟨w y.val y.prop, u _ _⟩
  obtain ⟨S, V⟩ := (isClosed_singleton.preimage v).isCompact.elim_nhds_subcover' w
    (fun y h => ((isBasis_countableBasis Z).isOpen (u y h)).mem_nhds (i y h))
  let t := S.image g
  refine ⟨_, mem_range_self t, ?_, ?_⟩
  · rintro ⟨y, z, d⟩
    obtain ⟨p, a, j⟩ := mem_iUnion₂.mp (V (show y ∈ K from d))
    exact z (mem_iUnion₂.mpr ⟨g p, Finset.mem_image_of_mem g a, j⟩)
  intro y h; obtain ⟨z, rfl⟩ := s y
  have d : z ∈ G t := by
    by_contra g; exact h ⟨z, g, rfl⟩
  obtain ⟨i, m, l⟩ := mem_iUnion₂.mp d
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp m
  exact b _ _ l

private theorem t2_quotient [CompactSpace Z] [T2Space Z] (p : IsQuotientMap q)
    (h : IsClosed {y : Z×Z | q y.1=q y.2}) : T2Space Y := by
  let M := {y : Z×Z | q y.1=q y.2}
  have V : IsClosedMap q := by
    intro C k; apply p.isClosed_preimage.mp
    have e : q ⁻¹' (q '' C) = Prod.fst '' (M ∩ (univ ×ˢ C)) := by
      ext a; constructor; rintro ⟨v, k, u⟩; exact ⟨(a, v), ⟨Eq.symm u, mem_univ _, k⟩, rfl⟩
      rintro ⟨⟨x, y⟩, ⟨h, -, k⟩, rfl⟩; exact ⟨y, k, Eq.symm (show q x = q y from h)⟩
    rw [e]; exact ((h.inter (isClosed_univ.prod k)).isCompact.image continuous_fst).isClosed
  have v (x : Y) : IsCompact (q ⁻¹' {x}) := by
    obtain ⟨x, rfl⟩ := p.surjective x
    exact (h.preimage (show Continuous (fun y : Z => (y, x)) by fun_prop)).isCompact
  constructor
  intro x y e
  obtain ⟨a, b, u, r, c, d, H⟩ := SeparatedNhds.of_isCompact_isCompact (v x) (v y)
    (Disjoint.preimage _ (disjoint_singleton.mpr e))
  refine ⟨_, _, (V _ u.isClosed_compl).isOpen_compl, (V _ r.isClosed_compl).isOpen_compl,
    fun ⟨w, t, v⟩ => t (c v), fun ⟨w, t, v⟩ => t (d v), disjoint_left.mpr fun z f g => ?_⟩
  obtain ⟨z, rfl⟩ := p.surjective z
  exact disjoint_left.mp H (show z ∈ a from by by_contra v; exact f ⟨_, v, rfl⟩) (by by_contra v; exact g ⟨_, v, rfl⟩)

end metric

variable [MetricSpace X]

structure NullFamily {X : Type*} [MetricSpace X] (A : ι → Set X) : Prop where
  closed (i) : IsClosed (A i)
  disjoint : Pairwise (Disjoint on A)
  null (ε : ℝ) : 0 < ε → {i | ¬SmallImage ε id (A i)}.Finite

namespace NullFamily
variable {A : ι → Set X} (p : NullFamily A)

def setoid : Setoid X where
  r x y := x = y ∨ ∃ i, x ∈ A i ∧ y ∈ A i
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun h => h.elim (.inl ∘ Eq.symm) (fun ⟨i, t, u⟩ => Or.inr ⟨i, u, t⟩)
    trans := fun h k => by
      rcases h with rfl|⟨i,t,u⟩; exact k
      rcases k with rfl|⟨j,a,b⟩; exact Or.inr ⟨i,t,u⟩
      obtain rfl : i = j := Classical.byContradiction (fun e => disjoint_left.mp (p.disjoint e) u a)
      exact Or.inr ⟨i, t, b⟩ }

lemma closed_relation : IsClosed {z : X×X | p.setoid.r z.1 z.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ e
  let ε := dist x y /2
  have i : x ≠ y := fun v => e (Or.inl v)
  have d := dist_pos.mpr i
  have h : 0 < ε := half_pos d
  let S := {i | ¬SmallImage ε id (A i)}; let U := ⋃ i∈ S, A i ×ˢ A i
  have b : (x, y) ∉ U := fun t => by
    obtain ⟨i, -, t⟩ := mem_iUnion₂.mp t; exact e (Or.inr ⟨_, t⟩)
  filter_upwards [((p.null ε h).isClosed_biUnion (fun i _ => (p.closed i).prod
          (p.closed i))).isOpen_compl.mem_nhds b,
    (show IsOpen {t : X×X | ε < dist t.1 t.2} from isOpen_lt continuous_const (continuous_fst.dist continuous_snd)).mem_nhds
      (x := (x, y)) (half_lt_self d)] with z t v
  rintro (H|⟨j,a,b⟩)
  · exact dist_pos.mp (h.trans (show ε < dist z.1 z.2 from v)) H
  exact t (mem_iUnion₂.mpr ⟨j, (show j ∈ S from fun u =>
    not_lt_of_ge (show ε < dist z.1 z.2 from v).le (u z.1 a z.2 b)), ⟨a, b⟩⟩)

abbrev Space := Quotient p.setoid

abbrev proj : X → p.Space := Quotient.mk _

theorem proj_eq_iff (x y) : p.proj x = p.proj y ↔ x = y ∨ ∃ i, x ∈ A i ∧ y ∈ A i := Quotient.eq''

theorem cont : Continuous p.proj := continuous_quotient_mk'

theorem surj : Surjective p.proj := Quotient.mk_surjective

variable [CompactSpace X]

instance : T2Space p.Space := t2_quotient (q := p.proj) isQuotientMap_quotient_mk'
    (by simp_rw [proj_eq_iff]; exact p.closed_relation)

instance : SecondCountableTopology p.Space := secondCountable_quotient p.cont p.surj
noncomputable scoped instance : MetricSpace p.Space := TopologicalSpace.metrizableSpaceMetric _

omit [CompactSpace X] in
theorem fiber_eq {i : ι} {x : X} (h : x ∈ A i) : p.proj ⁻¹' {p.proj x} = A i := by
  ext a; constructor <;> intro u
  · rcases (p.proj_eq_iff a x).1 u with rfl|⟨j,a,b⟩; exact h
    obtain rfl : i = j := Classical.byContradiction (fun e => disjoint_left.mp (p.disjoint e) h b)
    exact a
  exact (p.proj_eq_iff a x).2 (Or.inr ⟨i, u, h⟩)

omit [CompactSpace X] in
theorem nullFibers : HasNullFibers p.proj := by
  classical
  intro ε h

  cases isEmpty_or_nonempty X
  · exact finite_empty.subset (fun x t => by obtain ⟨x, -⟩ := p.surj x; exact isEmptyElim x)
  let : Inhabited X := Classical.inhabited_of_nonempty inferInstance
  let f (i : ι) := if h : (A i).Nonempty then h.choose else default
  refine ((p.null ε h).image (p.proj ∘ f)).subset ?_
  rintro z ⟨x, y, a, b, t⟩
  obtain ⟨i, c, d⟩ :=
    ((p.proj_eq_iff x y).1 (a.trans b.symm)).resolve_left (dist_pos.mp (h.trans_le t))
  have g : (A i).Nonempty := ⟨x, c⟩
  refine ⟨i, fun u => not_lt_of_ge t (u x c y d), (Eq.trans ?_ a)⟩
  apply (p.proj_eq_iff (f i) x).mpr; exact Or.inr ⟨i, by unfold f; rw [dite_eq_left g]; exact g.choose_spec, c⟩

end NullFamily

end

end OAI.Topology.Shrinking
