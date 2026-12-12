import OAI.Topology.Cell.Basic

/-!
Two null decompositions project onto the same space. A partial homeomorphism over a closed set
specifies the part that must stay fixed as the graphs are refined.
-/

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

-- All spaces used here have compatible metrics.

noncomputable section

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {f : X → Z} {g : Y → Z} {bX : Set X} {bY : Set Y} {bZ : Set Z} {x w : X} {y : Y}

/-- Values with two preimages at least `ε` apart. -/
def largeFibers (f : X → Z) (ε : ℝ) := {z | ∃ x y, f x = z ∧ f y = z ∧ ε ≤ dist x y}

def multipleValues (f : X → Z) := {z | ∃ x y, f x = z ∧ f y = z ∧ x ≠ y}

def HasNullFibers (f : X → Z) := ∀ ε > 0, (largeFibers f ε).Finite

omit [MetricSpace Z] in
lemma largeFibers_subset {ε : ℝ} (h : 0 < ε) : largeFibers f ε ⊆ multipleValues f := by
  rintro z ⟨x, y, a, b, v⟩
  exact ⟨x, y, a, b, dist_pos.mp (h.trans_le v)⟩

omit [MetricSpace Z] in
theorem HasNullFibers.countable (p : HasNullFibers f) : (multipleValues f).Countable := by
  refine Set.Countable.mono ?_ (countable_iUnion (fun n :
        ℕ => (p (1 / (n+1)) (by positivity)).countable))
  rintro z ⟨x, y, a, b, e⟩
  obtain ⟨n, h⟩ := exists_nat_one_div_lt (dist_pos.mpr e)
  exact mem_iUnion.mpr ⟨n, x, y, a, b, h.le⟩

structure BoundaryProjection (bX : Set X) (bZ : Set Z) where
  q : X → Z
  surj : Surjective q
  cont : Continuous q
  preimage_boundary : q ⁻¹' bZ = bX
  boundary_regular : Disjoint bZ (multipleValues q)
  nullFibers : HasNullFibers q
  nowhereDense : IsNowhereDense (multipleValues q)

structure Comparison (bX : Set X) (bY : Set Y) (bZ : Set Z) where
  left : BoundaryProjection bX bZ
  right : BoundaryProjection bY bZ
  fixedSet : Set Z
  boundary_subset : bZ ⊆ fixedSet
  closed_fixedSet : IsClosed fixedSet
  regular_left : Disjoint (frontier fixedSet) (multipleValues left.q)
  regular_right : Disjoint (frontier fixedSet) (multipleValues right.q)
  separate_left (z : Z) : z ∉ fixedSet → z ∈ multipleValues left.q → z ∉ closure (multipleValues right.q)
  separate_right (z : Z) : z ∉ fixedSet → z ∈ multipleValues right.q → z ∉ closure (multipleValues left.q)
  fixedGraph : CompactGraph (left.q ⁻¹' fixedSet) (right.q ⁻¹' fixedSet)
  commutes (x : X) (y : Y) : fixedGraph.rel x y → left.q x = right.q y

variable (p : Comparison bX bY bZ)

namespace Comparison

def rel (x : X) (y : Y) :=
  p.fixedGraph.rel x y ∨ (p.left.q x ∉ p.fixedSet ∧ p.left.q x = p.right.q y)

abbrev graph := {z : X × Y | p.rel z.1 z.2}

def symm : Comparison bY bX bZ where
  left := p.right
  right := p.left
  fixedSet := p.fixedSet
  boundary_subset := p.boundary_subset
  closed_fixedSet := p.closed_fixedSet
  regular_left := p.regular_right
  regular_right := p.regular_left
  separate_left := p.separate_right
  separate_right := p.separate_left
  fixedGraph := p.fixedGraph.symm
  commutes _ _ h := (p.commutes _ _ h).symm

lemma symm_rel {x y} : p.symm.rel y x ↔ p.rel x y := by
  apply or_congr (show _ from Iff.rfl)
  exact ⟨fun ⟨h, u⟩ => ⟨u ▸ h, u.symm⟩, fun ⟨h, u⟩ => ⟨u ▸ h, u.symm⟩⟩

lemma projections_eq {x y} (h : p.rel x y) : p.left.q x = p.right.q y :=
  h.elim (p.commutes x y) (·.2)

lemma rel_fixed {x y} (h : p.rel x y) (k : p.left.q x ∈ p.fixedSet) : p.fixedGraph.rel x y :=
  h.resolve_right (fun t => t.1 k)

theorem graph_closed : IsClosed p.graph := by
  let N : Set (X × Y) := {v | p.left.q v.1 = p.right.q v.2} ∩
    (p.left.q ∘ Prod.fst) ⁻¹' (interior p.fixedSet)ᶜ
  have h := isClosed_eq (p.left.cont.comp continuous_fst) (p.right.cont.comp continuous_snd)
  suffices k : p.graph = p.fixedGraph.graph ∪ N by
    rw [k]; exact p.fixedGraph.compact.isClosed.union (h.inter
      (isOpen_interior.isClosed_compl.preimage (p.left.cont.comp continuous_fst)))
  ext ⟨x, y⟩
  constructor
  · rintro (a|⟨b,e⟩); exact Or.inl a; exact Or.inr ⟨e, fun h => b (interior_subset h)⟩
  rintro (f|⟨d,k⟩); exact Or.inl f
  by_cases h : p.left.q x ∈ p.fixedSet
  · obtain ⟨w, a⟩ := p.fixedGraph.dom.mpr h
    rcases eq_or_ne y w with rfl|e; exact Or.inl a
    exact False.elim (disjoint_left.mp p.regular_right (show p.left.q x ∈
          frontier p.fixedSet from ⟨subset_closure h, k⟩)
      ⟨y, w, Eq.symm (show p.left.q x = _ from d), (p.commutes x w a).symm, e⟩)
  exact Or.inr ⟨h, d⟩

lemma exists_right (x : X) : ∃ y, p.rel x y := by
  by_cases h : p.left.q x ∈ p.fixedSet
  · exact (p.fixedGraph.dom.mpr h).imp (fun _ => Or.inl)
  obtain ⟨y, v⟩ := p.right.surj (p.left.q x)
  exact ⟨y, Or.inr ⟨h, v.symm⟩⟩

lemma exists_left (y : Y) : ∃ x, p.rel x y := (p.symm.exists_right y).imp (fun _ => p.symm_rel.mp)

lemma smallSlices {ε : ℝ} (h : largeFibers p.left.q ε ⊆ p.fixedSet) (k : 0 < ε) :
    ∀ x w y, p.rel x y → p.rel w y → dist x w < ε := by
  intro x u y b a
  by_cases k : p.right.q y ∈ p.fixedSet
  · rwa [p.fixedGraph.left_unique (p.rel_fixed b ((p.projections_eq b).symm ▸ k))
        (p.rel_fixed a ((p.projections_eq a).symm ▸ k)), dist_self]
  exact lt_of_not_ge (fun t => k (h ⟨x, u, p.projections_eq b, p.projections_eq a, t⟩))

end Comparison

end

end OAI.Topology.Shrinking

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section
variable {X Y Z ι : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
 [CompactSpace X] [CompactSpace Y]

/-- Points of the relation with the same second coordinate have first coordinates less than `ε`
apart. -/
def HasSmallSlices (N : Set (X × Y)) (ε : ℝ) := ∀ ⦃x x' y⦄, (x, y) ∈ N → (x', y) ∈ N → dist x x' < ε

theorem exists_open_thickening {F : Set (X × Y)} (c : IsClosed F) {ε : ℝ} (h : HasSmallSlices F ε) :
    ∃ U, IsOpen U ∧ F ⊆ U ∧ HasSmallSlices U ε := by
  let B : Set ((X × Y) × (X × Y)) := {z | ¬(z.1.2 = z.2.2 ∧ ε ≤ dist z.1.1 z.2.1)}
  have W : IsOpen B := ((isClosed_eq (continuous_snd.comp continuous_fst)
    (continuous_snd.comp continuous_snd)).inter (isClosed_le continuous_const
    ((continuous_fst.comp continuous_fst).dist (continuous_fst.comp continuous_snd)))).isOpen_compl
  have J : F ×ˢ F ⊆ B := by
    rintro ⟨⟨x, b⟩, ⟨y, a⟩⟩ ⟨t, v⟩ ⟨w, u⟩; obtain rfl : b = a := w; exact (h t v).not_ge u
  obtain ⟨A, C, a, t, u, v, r⟩ := generalized_tube_lemma c.isCompact c.isCompact W J
  refine ⟨A ∩ C, a.inter t, subset_inter u v, fun x x' y k u => ?_⟩
  exact lt_of_not_ge (fun m => r (show ((x, y), (x', y)) ∈ _ from ⟨k.1, u.2⟩) ⟨rfl, m⟩)

theorem relation_limit {R : ι → Set (X × Y)} {s : ι} {K U : Set (X × Y)}
    (c : ∀ i, IsClosed (R i)) (a : ∀ i (x : X), ∃ y : Y, (x, y) ∈ R i)
    (b : ∀ i (y : Y), ∃ x : X, (x, y) ∈ R i) (m : ∀ i, K ⊆ R i) (o : IsOpen U) (u : R s ⊆ U)
    (d : ∀ ε > 0, ∀ i, ∀ V, IsOpen V → R i ⊆ V → ∃ j, R j ⊆ V ∧ HasSmallSlices (R j) ε)
    (d' : ∀ ε > 0, ∀ i, ∀ V, IsOpen V → R i ⊆ V → ∃ j, R j ⊆ V ∧ HasSmallSlices
        (Prod.swap ⁻¹' R j) ε) :
    ∃ r : CompactGraph (univ : Set X) (univ : Set Y), K ⊆ r.graph ∧ r.graph ⊆ U := by
  classical
  let S := { x : ι × Set (X × Y) // IsOpen x.2 ∧ R x.1 ⊆ x.2 }
  let ε (n : ℕ) := 1 / (n+1 : ℝ)
  have w (n : ℕ) (A : S) :
      ∃ B : S, closure B.val.2 ⊆ A.val.2 ∧ HasSmallSlices (closure B.val.2) (ε n) ∧
      HasSmallSlices (Prod.swap ⁻¹' closure B.val.2) (ε n) := by
    have p : 0 < ε n := by unfold ε; positivity
    obtain ⟨i, f, h⟩ := d (ε n) p A.val.1 A.val.2 A.prop.1 A.prop.2
    obtain ⟨v, t, V, H⟩ := exists_open_thickening (c i) h
    obtain ⟨j, e, g⟩ := d' (ε n) p i _ (t.inter A.prop.1) (subset_inter V f)
    obtain ⟨W, w, S', L⟩ := exists_open_thickening ((c j).preimage continuous_swap) g
    obtain ⟨F, K', u, Y⟩ := normal_exists_closure_subset (c j)
      ((t.inter A.prop.1).inter (w.preimage continuous_swap))
      (subset_inter e (fun x v => S' (show x.swap ∈ _ from Prod.swap_swap x ▸ v)))
    refine ⟨⟨(j, F), K', u⟩, fun _ z => (Y z).1.2,
      fun x x' v h k => H (Y h).1.1 (Y k).1.1, fun x x' v h k => ?_⟩
    exact L (Y (show (v, x) ∈ closure F from h)).2 (Y (show (v, x') ∈ closure F from k)).2
  choose next e l r using w
  let φ : ℕ → S := fun n => Nat.rec (next 0 ⟨(s, U), o, u⟩) (fun n p => next (n+1) p) n
  let D (n : ℕ) := closure (φ n).val.2
  let C := ⋂ n, D n
  have j (n : ℕ) : R (φ n).val.1 ⊆ D n := subset_trans (φ n).prop.2 subset_closure
  have A (n : ℕ) : D (n+1) ⊆ D n := subset_trans (e (n+1) (φ n)) subset_closure
  have t (n : ℕ) : HasSmallSlices (D n) (ε n) := by cases n with
    | zero => exact l 0 ⟨(s,U),o,u⟩
    | succ n => exact l (n+1) (φ n)
  have t' (n : ℕ) : HasSmallSlices (Prod.swap ⁻¹' D n) (ε n) := by cases n with
    | zero => exact r 0 ⟨(s,U),o,u⟩
    | succ n => exact r (n+1) (φ n)
  refine ⟨{
    rel := fun x y => (x, y) ∈ C
    compact := (isClosed_iInter (fun n => (show IsClosed (D n) from isClosed_closure))).isCompact
    dom := ?_
    ran := ?_
    eq_iff := ?_ }, ?_, ?_⟩
  · intro x; refine iff_of_true ?_ (mem_univ _)
    have h (n : ℕ) : IsClosed (Prod.mk x ⁻¹' D n) :=
      isClosed_closure.preimage (Continuous.prodMk_right _)
    obtain ⟨y, f⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => Prod.mk x ⁻¹' D n)
      (fun n => (preimage_mono (f := Prod.mk x) (A n))) (fun n => (a (φ n).val.1 x).imp (fun y p => j n p))
      (h 0).isCompact h
    exact ⟨y, mem_iInter.mpr (fun n => mem_iInter.mp f n)⟩
  · intro y; refine iff_of_true ?_ (mem_univ _)
    have h (n : ℕ) : IsClosed ((fun x : X => (x, y)) ⁻¹' D n) :=
      isClosed_closure.preimage (Continuous.prodMk_left _)
    obtain ⟨x, f⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => (fun x : X => (x, y)) ⁻¹' D n)
      (fun n => (preimage_mono (f := fun x : X => (x, y)) (A n)))
      (fun n => (b (φ n).val.1 y).imp (fun x p => j n p)) (h 0).isCompact h
    exact ⟨x, mem_iInter.mpr (fun n => mem_iInter.mp f n)⟩
  · intro x y x' y' h g; constructor
    · rintro rfl; by_contra u
      obtain ⟨n, k⟩ := exists_nat_one_div_lt (dist_pos.mpr u)
      exact k.not_ge (t' n (show (y, x) ∈ _ from mem_iInter.mp h n) (mem_iInter.mp g n)).le
    rintro rfl; by_contra u
    obtain ⟨n, k⟩ := exists_nat_one_div_lt (dist_pos.mpr u)
    exact k.not_ge (t n (mem_iInter.mp h n) (mem_iInter.mp g n)).le
  · exact subset_iInter (fun n => (m _).trans (j n))
  · exact (iInter_subset D 0).trans (e 0 ⟨(s, U), o, u⟩)

end

end OAI.Topology.Shrinking
