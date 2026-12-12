import OAI.Topology.NeighborhoodRetract

/-!
A subdivision into arcs shows that compact one-manifolds and closed framed links have Euler
characteristic zero.
-/

namespace OAI.Topology.NeighborhoodRetract

noncomputable section
open Function Set _root_.Topology TopologicalSpace Filter Metric
open scoped Classical

open AlexanderSpanier

variable {X : Type} [TopologicalSpace X]

structure Arc (X : Type) [TopologicalSpace X] where
  chart : OpenPartialHomeomorph ℝ X
  a : ℝ
  b : ℝ
  lt : a < b
  domain : Icc a b ⊆ chart.source

namespace Arc

variable (r s : Arc X)

abbrev lo := r.chart r.a

abbrev hi := r.chart r.b

def openArc := r.chart '' Ioo r.a r.b

def closedArc := r.chart '' Icc r.a r.b

variable {x : X} {t : ℝ}

lemma openArc_subset : r.openArc ⊆ r.closedArc := image_mono Ioo_subset_Icc_self

lemma mem_image_iff {L : Set ℝ} (h : L ⊆ Icc r.a r.b) (e : t ∈ Icc r.a r.b) :
    r.chart t ∈ r.chart '' L ↔ t ∈ L :=
  ⟨fun ⟨_y, hy, he⟩ => r.chart.injOn (r.domain (h hy)) (r.domain e) he ▸ hy,
      fun x => mem_image_of_mem _ x⟩

lemma left_mem : r.a ∈ Icc r.a r.b := ⟨le_rfl, r.lt.le⟩

lemma right_mem : r.b ∈ Icc r.a r.b := ⟨r.lt.le, le_rfl⟩

lemma compact : IsCompact r.closedArc :=
  isCompact_Icc.image_of_continuousOn (r.chart.continuousOn.mono r.domain)

lemma isOpen_openArc : IsOpen r.openArc :=
  r.chart.isOpen_image_of_subset_source isOpen_Ioo (Ioo_subset_Icc_self.trans r.domain)

lemma endpoints_ne : r.lo ≠ r.hi :=
  fun h => r.lt.ne (r.chart.injOn (r.domain r.left_mem) (r.domain r.right_mem) h)

lemma connected : IsConnected r.openArc :=
  ⟨(nonempty_Ioo.mpr r.lt).image _, isPreconnected_Ioo.image _
  (r.chart.continuousOn.mono (Ioo_subset_Icc_self.trans r.domain))⟩

lemma closure_openArc [T2Space X] : closure r.openArc = r.closedArc := by
  apply Subset.antisymm (closure_minimal r.openArc_subset r.compact.isClosed)
  unfold openArc closedArc; nth_rw 1 [← closure_Ioo r.lt.ne]
  exact (r.chart.continuousOn.mono ((closure_Ioo r.lt.ne) ▸ r.domain)).image_closure

lemma lo_mem_endpoints [T2Space X] : r.lo ∈ closure r.openArc \ r.openArc := by
  rw [r.closure_openArc]; exact ⟨mem_image_of_mem _ r.left_mem, fun e => lt_irrefl _ (((r.mem_image_iff Ioo_subset_Icc_self r.left_mem).1 e).1)⟩

lemma hi_mem_endpoints [T2Space X] : r.hi ∈ closure r.openArc \ r.openArc := by
  rw [r.closure_openArc]; exact ⟨mem_image_of_mem _ r.right_mem, fun e => lt_irrefl _ (((r.mem_image_iff Ioo_subset_Icc_self r.right_mem).1 e).2)⟩

lemma endpoints_eq [T2Space X] : closure r.openArc \ r.openArc = ({r.lo, r.hi} : Set X) := by
  ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rw [r.closure_openArc]; rintro ⟨⟨x, h, rfl⟩, v⟩
    have e : x ∉ Ioo r.a r.b := fun m => v (mem_image_of_mem _ m)
    rcases eq_or_lt_of_le h.1 with w|w
    · rw [← w]; exact Or.inl rfl
    rcases eq_or_lt_of_le h.2 with y|y
    · rw [y]; exact Or.inr rfl
    exact (e ⟨w, y⟩).elim
  rintro (h|h) <;> subst_vars; exact r.lo_mem_endpoints; exact r.hi_mem_endpoints

lemma hasEuler_closure [T2Space X] : HasEuler (closure r.openArc) 1 := by
  rw [r.closure_openArc]; exact hasEuler_homeomorph (r.chart.homeomorphOfImageSubsetSource r.domain rfl) (hasEuler_convex (E := ℝ) isCompact_Icc (convex_Icc _ _) (nonempty_Icc.mpr r.lt.le))

def subarc (u v : ℝ) (e : r.a ≤ u) (f : v ≤ r.b) (h : u < v) : Arc X :=
  ⟨r.chart, u, v, h, (Icc_subset_Icc e f).trans r.domain⟩

end Arc

variable {V : Finset X} {T U : Set X}

abbrev endpoints (T : Set X) := closure T \ T

def Edge (V : Finset X) (T : Set X) :=
  ∃ r : Arc X, T = r.openArc ∧ r.lo ∈ V ∧ r.hi ∈ V ∧ Disjoint T (↑V)

variable [T2Space X]
namespace Edge

lemma endpoints (e : Edge V T) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ NeighborhoodRetract.endpoints T = {x, y} := by
  obtain ⟨r, rfl, h, k, -⟩ := e; exact ⟨_, h, _, k, r.endpoints_ne, r.endpoints_eq⟩

lemma open_connected_with_endpoints (e : Edge V T) :
    IsOpen T ∧ IsConnected T ∧ Disjoint T (↑V) ∧ NeighborhoodRetract.endpoints T ⊆
      (↑V : Set X) := by
  obtain ⟨r, rfl, h, k, m⟩ := e; refine ⟨r.isOpen_openArc, r.connected, m, ?_⟩
  rw [NeighborhoodRetract.endpoints, r.endpoints_eq]; exact insert_subset (s := {r.hi}) (Finset.mem_coe.mpr h) (singleton_subset_iff.mpr k)

lemma eq (e : Edge V T) (h : Edge V U) (m : ¬ Disjoint T U) : T = U := by
  have l {T U} (e : Edge V T) (h : Edge V U) (m : (T ∩ U).Nonempty) : T ⊆ U := by
    apply e.open_connected_with_endpoints.2.1.2.subset_left_of_subset_union
      h.open_connected_with_endpoints.1 isClosed_closure.isOpen_compl
      ((show Disjoint (closure U) (closure U)ᶜ from disjoint_compl_right).mono_left subset_closure) _ m
    intro x hx; by_cases l : x ∈ U
    · exact Or.inl l
    exact Or.inr (fun u => Set.disjoint_left.mp e.open_connected_with_endpoints.2.2.1 hx
        (h.open_connected_with_endpoints.2.2.2 ⟨u, l⟩))
  have h1 := Set.not_disjoint_iff_nonempty_inter.mp m
  exact Subset.antisymm (l e h h1) (l h e (inter_comm T U ▸ h1))

end Edge

namespace Arc
variable (r : Arc X)

omit [T2Space X] in
private lemma finite_params [DecidableEq ℝ] (V : Finset X) :
    (Icc r.a r.b ∩ r.chart ⁻¹' ↑V).Finite := by
  apply (V.finite_toSet.image r.chart.symm).subset
  intro x ⟨hx, he⟩; exact ⟨_, he, r.chart.left_inv (r.domain hx)⟩

omit [T2Space X] in
private lemma exists_adjacent_vertices (x : ℝ) (hx : x ∈ Ioo r.a r.b) (h : r.lo ∈ V)
    (e : r.hi ∈ V) :
    ∃ u v : ℝ, r.a ≤ u ∧ u < x ∧ x < v ∧ v ≤ r.b ∧ r.chart u ∈ V ∧ r.chart v ∈ V ∧
      ∀ y ∈ Ioo u v, r.chart y ∈ V → y = x := by
  let W := Icc r.a r.b ∩ r.chart ⁻¹' ↑V
  let s : Finset ℝ := (r.finite_params V).toFinset
  have w (x : ℝ) : x ∈ s ↔ x ∈ W := Set.Finite.mem_toFinset _
  obtain ⟨u, hu, p, P⟩ :=
    Finset.exists_next_left (show ∃ i ∈ s, i < x from ⟨_, (w _).2 ⟨r.left_mem, h⟩, hx.1⟩)
  obtain ⟨v, hv, q, Q⟩ :=
    Finset.exists_next_right (show ∃ i ∈ s, x < i from ⟨_, (w _).2 ⟨r.right_mem, e⟩, hx.2⟩)
  obtain ⟨l, t⟩ := (w _).1 hu; obtain ⟨b, k⟩ := (w _).1 hv
  refine ⟨u, v, l.1, p, q, b.2, t, k, fun y hy h => ?_⟩
  have i := (w y).2 ⟨⟨l.1.trans hy.1.le, hy.2.le.trans b.2⟩, h⟩
  exact le_antisymm (le_of_not_gt fun he => hy.2.not_ge (Q y i he))
    (le_of_not_gt fun he => hy.1.not_ge (P y i he))

omit [T2Space X] in
theorem between_edges {x : X} (e : x ∈ r.openArc) (h : r.lo ∈ V) (t : r.hi ∈ V) (p : x ∉ V) :
    ∃ T, Edge V T ∧ x ∈ T := by
  obtain ⟨x, hx, rfl⟩ := e; obtain ⟨u, v, l, s, j, b, U, T, E⟩ := r.exists_adjacent_vertices x hx h t
  let c := r.subarc u v l b (s.trans j)
  refine ⟨c.openArc, ⟨c, rfl, U, T, ?_⟩, mem_image_of_mem _ ⟨s, j⟩⟩
  apply Set.disjoint_left.mpr; rintro _ ⟨y, hy, rfl⟩ i; exact p ((E y hy i) ▸ (show r.chart y ∈ V from i))

theorem exists_two_edges {x : X} (e : x ∈ r.openArc) (h : r.lo ∈ V) (t : r.hi ∈ V) (p : x ∈ V) :
    ∃ S T, S ≠ T ∧ Edge V S ∧ Edge V T ∧ x ∈ endpoints S ∧ x ∈ endpoints T ∧ ∀ U, Edge V U → x ∈
      endpoints U → U = S ∨ U = T := by
  obtain ⟨x, hx, rfl⟩ := e; obtain ⟨u, v, l, s, j, b, A, B, E⟩ := r.exists_adjacent_vertices x hx h t
  let L := r.subarc u x l hx.2.le s; let P := r.subarc x v hx.1.le b j
  have eL : Edge V L.openArc := ⟨L, rfl, A, p, Set.disjoint_left.mpr (by
    rintro _ ⟨y, hy, rfl⟩ h; exact hy.2.ne (E y ⟨hy.1, lt_trans (show y < x from hy.2) j⟩ h))⟩
  have eP : Edge V P.openArc := ⟨P, rfl, p, B, Set.disjoint_left.mpr (by
    rintro _ ⟨y, hy, rfl⟩ h; exact Ne.symm (show x ≠ y from (show x < y from hy.1).ne) (E y ⟨lt_trans s hy.1, hy.2⟩ h))⟩
  refine ⟨L.openArc, P.openArc, ?_, eL, eP, L.hi_mem_endpoints, P.lo_mem_endpoints, ?_⟩
  · intro e; have hd : Disjoint L.openArc P.openArc := Set.disjoint_left.mpr (by
      rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h⟩; have e : z = y := r.chart.injOn (P.domain (Ioo_subset_Icc_self hz)) (L.domain (Ioo_subset_Icc_self hy)) h; exact (show y < x from hy.2).not_ge ((e ▸ hz.1 : x < y).le))
    obtain ⟨y, hy⟩ := L.connected.1; exact Set.disjoint_left.mp hd hy (e ▸ hy)
  intro T k ⟨a, i⟩
  let M := r.subarc u v l b (lt_trans s j)
  have N :=
    M.isOpen_openArc.mem_nhds (show r.chart x ∈ M.openArc from mem_image_of_mem r.chart ⟨s, j⟩)
  obtain ⟨y, ⟨z, hz, rfl⟩, h⟩ := mem_closure_iff_nhds.mp a _ N
  change r.chart z ∈ T at h
  rcases lt_or_gt_of_ne (show z≠x from fun m => i (m ▸ h)) with e|e
  · exact Or.inl (k.eq eL (fun d => Set.disjoint_left.mp d h (mem_image_of_mem r.chart ⟨hz.1, e⟩)))
  exact Or.inr (k.eq eP (fun d => Set.disjoint_left.mp d h (mem_image_of_mem r.chart ⟨e, hz.2⟩)))

end Arc

end

end OAI.Topology.NeighborhoodRetract

namespace OAI.Topology.NeighborhoodRetract

noncomputable section
open Function Set _root_.Topology TopologicalSpace Filter Metric
open scoped Classical BigOperators

open AlexanderSpanier OAI.Geometry.Skein
variable {X E : Type} [TopologicalSpace X]
variable [MetrizableSpace X]

lemma hasEuler_finset (V : Finset X) : HasEuler (V : Set X) (V.card : ℤ) := by
  induction V using Finset.induction with
  | empty => rw [Finset.coe_empty,Finset.card_empty,Nat.cast_zero]; exact hasEuler_empty
  | insert x V h ih =>
    have e :=
      hasEuler_disjoint_union (A := (V : Set X)) V.finite_toSet.isCompact isCompact_singleton ih
      (hasEuler_singleton x) (Set.disjoint_singleton_right.mpr h)
    rw [show (↑(insert x V : Finset X) : Set X) = (V : Set X) ∪ {x} by ext; simp]; simpa [h] using e

variable {V : Finset X}

def finiteGraph (V : Finset X) (I : Finset (Set X)) := (V : Set X) ∪ ⋃ i ∈ I, closure i

omit [MetrizableSpace X] in
lemma finiteGraph_insert (j : Set X) (I : Finset (Set X)) :
    finiteGraph V (insert j I) = (finiteGraph V I∪closure j) := by
  rw [finiteGraph, finiteGraph, Finset.set_biUnion_insert]; grind

private lemma hasEuler_finiteGraph (I : Finset (Set X)) (e : ∀ i ∈ I, Edge V i) :
    IsCompact (finiteGraph V I) ∧ HasEuler (finiteGraph V I) (V.card-I.card : ℤ) := by
  induction I using Finset.induction with
  | empty =>
    have he : finiteGraph V ∅ = (V : Set X) := by simp [finiteGraph]
    rw [he, Finset.card_empty, Nat.cast_zero, sub_zero]; exact ⟨V.finite_toSet.isCompact, hasEuler_finset V⟩
  | insert j I h ih =>
    have H := e _ (Finset.mem_insert_self ..)
    replace e := fun y (hy : y ∈ I) => e y (Finset.mem_insert_of_mem hy)
    have w : finiteGraph V I ∩ closure j = endpoints j := by
      ext x; constructor
      · rintro ⟨k, n⟩; refine ⟨n, ?_⟩; intro hx
        apply Set.disjoint_left.mp H.open_connected_with_endpoints.2.2.1 hx; rcases k with l|l
        · exact l
        obtain ⟨t, ht, r⟩ := mem_iUnion₂.mp l
        exact ((e t ht).open_connected_with_endpoints.2.2.2) ⟨r,
            fun q => h ((H.eq (e t ht) (fun he => Set.disjoint_left.mp he hx q)) ▸ ht)⟩
      exact fun hx => ⟨Or.inl (H.open_connected_with_endpoints.2.2.2 hx), hx.1⟩
    obtain ⟨ck, c⟩ := ih e
    obtain ⟨r, rfl, -, -, -⟩ := H
    have cc : IsCompact (closure r.openArc) := r.closure_openArc ▸ r.compact
    rw [finiteGraph_insert]; refine ⟨ck.union cc, ?_⟩
    have inc : HasEuler (finiteGraph V I ∩ closure r.openArc : Set X) 2 := by
      rw [w, endpoints, r.endpoints_eq, ← show (↑({r.lo, r.hi} : Finset X) : Set X) =
          {r.lo, r.hi} by simp]
      simpa [r.endpoints_ne] using hasEuler_finset ({r.lo, r.hi} : Finset X)
    convert hasEuler_union ck cc c r.hasEuler_closure inc using 1; rw [Finset.card_insert_of_notMem h]; push_cast; abel

variable (X)

lemma hasEuler_of_arcs [CompactSpace X] (c : ∀ x : X, ∃ r : Arc X, x ∈ r.openArc) :
    HasEuler X 0 := by
  classical
  choose a ha using c
  obtain ⟨W, -, hw⟩ :=
    isCompact_univ.elim_nhds_subcover (fun x => (a x).openArc)
      (fun x _ => (a x).isOpen_openArc.mem_nhds (ha x))
  let V := W.biUnion (fun i => ({(a i).lo, (a i).hi} : Finset X))
  have cover (x : X) : ∃ i∈W,x ∈ (a i).openArc := by obtain ⟨i,h,v⟩ := mem_iUnion₂.mp (hw (mem_univ x)); exact ⟨i,h,v⟩
  have lo x (hx : x ∈ W) : (a x).lo ∈ V := Finset.mem_biUnion.mpr ⟨x, hx, by simp⟩
  have hi x (hx : x ∈ W) : (a x).hi ∈ V := Finset.mem_biUnion.mpr ⟨x, hx, by simp⟩
  have e (x : (V : Set X)) :
      ∃ L : Finset (Set X), L.card = 2 ∧ ∀ i : Set X, i ∈ L ↔ Edge V i ∧ x.val ∈ endpoints i := by
    obtain ⟨i, u, h⟩ := cover x.val
    obtain ⟨l, r, he, a, b, H, P, Q⟩ := (a i).exists_two_edges h (lo i u) (hi i u) x.prop
    refine ⟨{l, r}, by simp [he], fun y => ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (e|e) <;> subst y; exacts [⟨a,H⟩,⟨b,P⟩]
    exact fun h => Q _ h.1 h.2
  choose L l h using e
  let J := Finset.univ.biUnion L
  have H (i : Set X) : i ∈ J ↔ Edge V i := by
    change _ ∈ Finset.biUnion _ _ ↔ _; rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨u, -, v⟩; exact ((h u i).1 v).1
    intro a; obtain ⟨x, hx, y, hy, -, hk⟩ := a.endpoints
    exact ⟨⟨x, hx⟩, Finset.mem_univ _, (h _ i).2 ⟨a, hk ▸ mem_insert x _⟩⟩
  have cnt : J.card = V.card := by
    let X0 := (V : Set X)
    let f (x : (V : Set X)) (i : Set X) : ℕ := if x.val ∈ endpoints i then 1 else 0
    have hp (x : (V : Set X)) : (∑ i ∈ J, f x i) = 2 := by
      unfold f; rw [Finset.sum_boole, show J.filter _ = L x from ?_]; simp [l]
      ext i; simp [H, h]
    have hv (i : Set X) (hi : i ∈ J) : (∑ x, f x i) = 2 := by
      obtain ⟨x, hx, y, hy, t, e⟩ := ((H i).1 hi).endpoints
      unfold f; rw [Finset.sum_boole]; have w : Finset.univ.filter (fun z => (z : (V : Set X)).val ∈ endpoints i) = ({⟨x, hx⟩, ⟨y, hy⟩} : Finset (V : Set X)) := by
        ext; simp [e, Subtype.ext_iff]
      rw [w]; simp [Subtype.ext_iff, t]
    have he (z : ℕ) : z*2 = z+z := mul_two z
    have s : (∑ x, ∑ i ∈ J, f x i) = (∑ i ∈ J, ∑ x, f x i) := Finset.sum_comm
    rw [Finset.sum_congr rfl hv] at s
    simp_rw [hp] at s
    simp at s; omega
  have k : finiteGraph V J = univ := eq_univ_of_forall (fun x => by
    by_cases u : x ∈ V
    · exact Or.inl u
    obtain ⟨i, hi, h⟩ := cover x
    obtain ⟨T, e, t⟩ :=
      (a i).between_edges h (lo i hi) (by exact Finset.mem_biUnion.mpr ⟨_, hi, by simp⟩) u
    exact Or.inr (mem_iUnion₂.mpr ⟨T, (H _).2 e, subset_closure t⟩))
  have m := (hasEuler_finiteGraph J (fun i hi => (H i).1 hi)).2; rw [cnt, sub_self, k] at m; exact hasEuler_homeomorph (Homeomorph.Set.univ X) m

lemma hasEuler_oneManifold [ChartedSpace (Euclidean 1) X] [CompactSpace X] : HasEuler X 0 := by
  apply hasEuler_of_arcs; intro x
  let D : Euclidean 1 ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean]); let c := (chartAt (Euclidean 1) x).trans D.toHomeomorph.toOpenPartialHomeomorph
  have he : x ∈ c.source := ⟨ChartedSpace.mem_chart_source x, by trivial⟩
  let y := c x; obtain ⟨r, s, w⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source he))
  have u : y - r/2 < y := sub_lt_self _ (half_pos s); have v : y < y+r/2 := lt_add_of_pos_right _ (half_pos s)
  have h : Icc (y-r/2) (y+r/2) ⊆ c.symm.source := by
    rw [← Real.closedBall_eq_Icc]; exact (closedBall_subset_ball (half_lt_self s)).trans w
  exact ⟨⟨c.symm, y-r/2, y+r/2, lt_trans u v, h⟩, y, ⟨u, v⟩, c.left_inv he⟩

variable {X}

lemma euler_link [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (s : FramedSubmanifold E X 1) (h : IsCompact s.support) :
    HasEuler s.support 0 := by
  have := isCompact_iff_compactSpace.mp h
  exact hasEuler_oneManifold _

end

end OAI.Topology.NeighborhoodRetract
