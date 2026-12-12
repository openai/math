import Mathlib.Topology.GDelta.MetrizableSpace
import OAI.Topology.AlexanderSpanier.Cohomology

/-!
Excision and the Mayer–Vietoris formula for the Euler characteristic of a pair.
-/

/-! Use germs around arbitrary locally closed subspaces. -/

namespace OAI.Topology.AlexanderSpanier.Euler

noncomputable section

open Set Filter _root_.Topology Function TopologicalSpace
open AlexanderSpanier

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {A B S : Set X}

section Retrieval

open Metric

private theorem exists_retraction_continuousAt [MetrizableSpace X] (A : Set X)
    (h : IsLocallyClosed A) (e : A.Nonempty) :
    ∃ f : X → A, (∀ x ∈ A, ContinuousAt f x) ∧ (∀ x : A, f x.val = x) := by
  let := metrizableSpaceMetric X
  obtain ⟨U, Z, hu, hz, E⟩ := h
  have near (x : X) : ∃ p : A, x ∈ U → dist x p.val ≤ 2 * infDist x A := by
    by_cases hx : x ∈ U
    · by_cases hx' : x ∈ A
      · exact ⟨⟨x, hx'⟩, fun _ => by simp [infDist_zero_of_mem hx']⟩
      have hp : 0 < infDist x A :=
        (infDist_pos_iff_notMem_closure e).mp fun q =>
          hx' (E.symm ▸ ⟨hx, closure_minimal (show A ⊆ Z by rw [E]; exact inter_subset_right) hz q⟩)

      obtain ⟨p, hp, d⟩ := (infDist_lt_iff e).mp
        (show infDist x A < 2 * infDist x A by linarith)
      exact ⟨⟨p, hp⟩, fun _ => d.le⟩
    · exact ⟨⟨_, e.choose_spec⟩, fun h => (hx h).elim⟩
  choose f hf using near
  have u : A ⊆ U := E.symm ▸ inter_subset_left
  have fix (x) (hx : x ∈ A) : x = (f x).val :=
    dist_le_zero.mp (by simpa only [infDist_zero_of_mem hx, mul_zero] using hf x (u hx))
  refine ⟨f, fun x hx => ?_, fun x => Subtype.ext (fix _ x.prop).symm⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hu.mem_nhds (u hx), ball_mem_nhds x (show 0 < ε/3 by positivity)]
    with y hy d
  change dist y x < ε/3 at d
  change dist (f y).val (f x).val < _
  rw [← fix x hx]
  linarith [dist_triangle (f y).val y x, dist_comm y (f y).val,
    hf y hy, show infDist y A ≤ dist y x from infDist_le_dist_of_mem hx]

variable (R : Type) [Ring R] (A : Set X)

def germEquivAbsolute [MetrizableSpace X] (h : IsLocallyClosed A) (n) :
    (germComplex R A).H n ≃ₗ[R] (absolute R A).H n :=
  LinearEquiv.ofBijective ((restrictToSet R A).onH n) (by
  rcases A.eq_empty_or_nonempty with he|he
  · apply Complex.Map.bijective_onH; intro i
    have := subsingleton_germ_empty R A (n := i) he
    have : Subsingleton ((absolute R A).M i) := subsingleton_germ_empty R _ (univ_eq_empty_iff.mpr (by rw [Set.isEmpty_coe_sort]; exact he))
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  obtain ⟨f, hf, e⟩ := exists_retraction_continuousAt A h he
  let p : (absolute R A).Map (germComplex R A) := germPullback R f (mapsTo_univ ..) hf
  constructor
  · apply LeftInverse.injective (g := p.onH n); intro x
    rw [← Complex.Map.onH_comp]
    change ((germPullback R (Subtype.val : A → X) _ _).comp (germPullback R f _ _)).onH _ _ = _
    have hc (x : X) (hx : x ∈ A) := continuous_subtype_val.continuousAt.comp (hf x hx)
    erw [← germPullback_comp R f _ _ _ _ _ hc, germPullback_congr R id _ (mapsTo_id A) _
        (fun _ _ => continuousAt_id) hc
      (fun x hx => (congrArg Subtype.val (e ⟨x, hx⟩)).symm), germPullback_id, Complex.Map.onH_id]
  apply RightInverse.surjective (g := p.onH n); intro x
  rw [← Complex.Map.onH_comp]
  change ((germPullback R f _ _).comp (germPullback R (Subtype.val : A → X) _ _)).onH _ _ = _
  have hv : f ∘ (Subtype.val : A → X) = id := funext e
  erw [← germPullback_comp R _ f _ _ _ _ (by rw [hv]; exact fun _ _ => continuousAt_id),
    germPullback_congr R id (f ∘ Subtype.val) (mapsTo_id _) _ (fun _ _ => continuousAt_id) _ (fun x _ => (e x).symm), germPullback_id, Complex.Map.onH_id])

end Retrieval

namespace Relative

def res (h : A ⊆ S) : (germComplex ℚ S).Map (germComplex ℚ A) :=
  germPullback ℚ id h (fun _ _ => continuousAt_id)

theorem onto (h : A ⊆ S) (n) : Surjective ((res h).component n) := by
  intro x
  obtain ⟨p, rfl⟩ := germ_surjective _ ℚ n x
  exact ⟨germ S n p, rfl⟩

abbrev relativeComplex (h : A ⊆ S) := Complex.SurjectiveMap.kernelComplex (res h)

variable (ha : A ⊆ S) (hb : B ⊆ S)

private theorem restrict_inter_eq_zero {n : ℕ} (x : (relativeComplex ha).M n) :
    (res (inter_subset_right (s := A) (t := B))).component n ((res hb).component n x.val) = 0 := by
  have h : (res ha).component n x.val = 0 := x.property
  obtain ⟨p, hp⟩ := germ_surjective _ ℚ n x.val
  rw [← hp] at h ⊢
  exact (germ_zero _).mpr
    (fun y hy => (germ_zero A).mp h y hy.1)

def excise :
    (relativeComplex ha).Map (relativeComplex (inter_subset_right (s := A) (t := B))) where
  component n := (((res hb).component n).comp ((Complex.SurjectiveMap.inclusion (res ha)).component n)).codRestrict _
    (restrict_inter_eq_zero ha hb)
  commutes n x := Subtype.ext ((res hb).commutes n x.val)

theorem excise_inj (c : S ⊆ A ∪ B) (n) : Injective ((excise ha hb).component n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext

  have a : (res ha).component n x.val = 0 := x.property
  have b : (res hb).component n x.val = 0 := congrArg Subtype.val hx
  obtain ⟨p, hp⟩ := germ_surjective _ ℚ n x.val
  rw [← hp] at a b ⊢
  apply (germ_zero _).mpr
  exact fun y hy => (c hy).elim ((germ_zero A).mp a y) ((germ_zero B).mp b y)

theorem excise_onto (sep : SeparatedNhds (A \ B) (B \ A)) (n) :
    Surjective ((excise ha hb).component n) := by
  classical
  obtain ⟨U, V, ou, ov, su, sv, dj⟩ := sep
  intro x
  obtain ⟨p, hp⟩ := germ_surjective _ ℚ n x.val
  have zero : ∀ y ∈ A ∩ B, p.NullAt y := by
    have e := LinearMap.mem_ker.mp x.property
    rw [← hp] at e
    exact (germ_zero _).mp e
  let q : TupleCochain ℚ X (n+1) := fun t => if t 0 ∈ V then p t else 0
  have qa : germ A n q = 0 := by
    apply (germ_zero _).mpr
    intro y hy
    by_cases m : y ∈ B
    · obtain ⟨s, hs, k⟩ := zero y ⟨hy, m⟩
      exact ⟨s, hs, fun t ht => by simp [q, k t ht]⟩
    exact ⟨U, ou.mem_nhds (su ⟨hy, m⟩), fun _ h =>
      ite_eq_right (Set.disjoint_left.mp dj (h 0))⟩
  refine ⟨⟨germ S n q, qa⟩, Subtype.ext ?_⟩
  rw [← hp]
  change germ B n q = _
  apply (germ_eq B).mpr
  intro y hy
  by_cases m : y ∈ A
  · obtain ⟨s, hs, k⟩ := zero y ⟨m, hy⟩
    exact ⟨s, hs, fun t ht => by simp [q, k t ht]⟩
  exact ⟨V, ov.mem_nhds (sv ⟨hy, m⟩), fun t ht => by simp [q, ht 0]⟩

abbrev count (C : Complex ℚ) (n : ℤ) := C.FiniteCohomology ∧ C.euler = n

variable {m n : ℤ}

private theorem transport {C D : Complex ℚ}
    (e : ∀ i, C.H i ≃ₗ[ℚ] D.H i) : count C n ↔ count D n := by
  rw [count, count, Complex.euler_equiv e]
  exact and_congr_left' ⟨Complex.FiniteCohomology.of_equiv (fun i => (e i).symm),
      Complex.FiniteCohomology.of_equiv e⟩

include hb in
theorem excision (c : S ⊆ A ∪ B) (sep : SeparatedNhds (A \ B) (B \ A)) :
    count (relativeComplex ha) n ↔ count (relativeComplex (show A ∩ B ⊆ B from inter_subset_right))
      n :=
  transport (fun i => LinearEquiv.ofBijective _ ((excise ha hb).bijective_onH
    (fun _ => ⟨excise_inj ha hb c _, excise_onto ha hb sep _⟩) i))

variable [MetrizableSpace X] (ls : IsLocallyClosed S) (la : IsLocallyClosed A)

theorem of_space (l : IsLocallyClosed A) :
    HasEuler A n ↔ count (germComplex ℚ A) n :=
  (transport (germEquivAbsolute ℚ A l)).symm

include ls la

theorem difference (a : HasEuler A m) (s : HasEuler S n) :
    count (relativeComplex ha) (n - m) := by
  rw [of_space ls] at s
  rw [of_space la] at a
  have k := Complex.SurjectiveMap.finiteCohomology_kernel _ (onto ha) s.1 a.1
  exact ⟨k, (eq_sub_iff_add_eq).mpr
    (a.2 ▸ s.2 ▸ (Complex.SurjectiveMap.euler_additive _ (onto ha) k s.1 a.1).symm)⟩

theorem sum (a : HasEuler A m) (k : count (relativeComplex ha) n) : HasEuler S (m + n) := by
  rw [of_space ls]
  rw [of_space la] at a
  have s := Complex.SurjectiveMap.finiteCohomology_domain _ (onto ha) k.1 a.1
  refine ⟨s, (Complex.SurjectiveMap.euler_additive _ (onto ha) k.1 s a.1).trans ?_⟩
  rw [show (relativeComplex ha).euler = n from k.2, a.2, add_comm]

theorem part (s : HasEuler S m) (k : count (relativeComplex ha) n) : HasEuler A (m - n) := by
  rw [of_space ls] at s
  rw [of_space la]
  have a := Complex.SurjectiveMap.finiteCohomology_codomain _ (onto ha) k.1 s.1
  refine ⟨a, ?_⟩
  rw [← k.2, ← s.2, Complex.SurjectiveMap.euler_additive _ (onto ha) k.1 s.1 a, add_sub_cancel_left]

end Relative

variable [MetrizableSpace X] {i a b u : ℤ}

structure ExcisivePair (A B : Set X) : Prop where
  left : IsLocallyClosed A
  right : IsLocallyClosed B
  locallyClosed_union : IsLocallyClosed (A ∪ B)
  separatedNhds : SeparatedNhds (A \ B) (B \ A)

theorem sep_of_closed (ha : IsClosed A) (hb : IsClosed B) :
    SeparatedNhds (A \ B) (B \ A) :=
  separatedNhds_iff_disjoint.mpr (completely_normal
    (Set.disjoint_left.mpr fun _ m n => n.2 (closure_minimal sdiff_subset ha m))
    (Set.disjoint_left.mpr fun _ m n => m.2 (closure_minimal sdiff_subset hb n)))

theorem sep_of_open (ha : IsOpen A) (hb : IsOpen B) :
    SeparatedNhds (A \ B) (B \ A) := by
  convert sep_of_closed hb.isClosed_compl ha.isClosed_compl using 1 <;> grind

theorem cover_closed (ha : IsClosed A) (hb : IsClosed B) : ExcisivePair A B :=
  ⟨ha.isLocallyClosed, hb.isLocallyClosed, (ha.union hb).isLocallyClosed, sep_of_closed ha hb⟩

theorem cover_open (ha : IsOpen A) (hb : IsOpen B) : ExcisivePair A B :=
  ⟨ha.isLocallyClosed, hb.isLocallyClosed, (ha.union hb).isLocallyClosed, sep_of_open ha hb⟩

namespace ExcisivePair

omit [MetrizableSpace X] in
theorem restrict (h : ExcisivePair A B) (hs : IsLocallyClosed S) : ExcisivePair (S ∩ A) (S ∩ B) :=
  ⟨hs.inter h.left,hs.inter h.right,by rw [← inter_union_distrib_left]; exact hs.inter h.locallyClosed_union,
   h.separatedNhds.mono (by grind) (by grind)⟩

open Relative

theorem union (h : ExcisivePair A B)
    (ha : HasEuler A a) (hb : HasEuler B b) (hi : HasEuler (A ∩ B : Set X) i) :
    HasEuler (A ∪ B : Set X) (a + b - i) := by
  rw [add_sub_assoc]
  apply Relative.sum subset_union_left h.locallyClosed_union h.left ha
  rw [Relative.excision subset_union_left subset_union_right .rfl h.separatedNhds]
  exact difference _ h.right (h.left.inter h.right) hi hb

theorem inter (h : ExcisivePair A B)
    (hu : HasEuler (A ∪ B : Set X) u) (ha : HasEuler A a) (hb : HasEuler B b) :
    HasEuler (A ∩ B : Set X) (a + b - u) := by
  rw [show a + b - u = b - (u - a) by abel]
  apply part inter_subset_right h.right (h.left.inter h.right) hb
  rw [← Relative.excision subset_union_left subset_union_right .rfl h.separatedNhds]
  exact difference _ h.locallyClosed_union h.left ha hu

end ExcisivePair

open Relative

omit [MetrizableSpace X] in
private theorem rel_eq (e : A = B) {ha : A ⊆ S} {hb : B ⊆ S} :
    count (relativeComplex ha) i ↔ count (relativeComplex hb) i := by
  subst B
  rfl

omit [MetrizableSpace X] in
private theorem rel_slice (h : ExcisivePair A B)
    (cs : S ⊆ A ∪ B) :
    count (relativeComplex (show S ∩ A ⊆ S from inter_subset_left)) i ↔
    count (relativeComplex (show (S ∩ B) ∩ A ⊆ S ∩ B from inter_subset_left)) i := by
  rw [Relative.excision inter_subset_left
    (show S ∩ B ⊆ S from inter_subset_left) (by grind)
    (h.separatedNhds.mono (by grind) (by grind))]
  have e : S ∩ A ∩ (S ∩ B) = S ∩ B ∩ A := by grind
  exact (rel_eq e)

/-- If two spaces agree on one patch of an open or closed cover, their Euler difference equals
that on the other patch. No finiteness needed on overlap (or on the fixed patch). -/
theorem ExcisivePair.delta (h : ExcisivePair A B) {T : Set X} {t : ℤ}
    (ls : IsLocallyClosed S) (lt : IsLocallyClosed T)
    (cs : S ⊆ A ∪ B) (ct : T ⊆ A ∪ B)
    (same : S ∩ B = T ∩ B)
    (hs : HasEuler S u)
    (sa : HasEuler (S ∩ A : Set X) a) (ta : HasEuler (T ∩ A : Set X) t) :
    HasEuler T (u + (t - a)) := by
  rw [show u + (t - a) = t + (u - a) by abel]
  apply Relative.sum inter_subset_left lt (lt.inter h.left) ta
  rw [rel_slice h ct, ← same, ← rel_slice h cs]
  exact difference _ ls (ls.inter h.left) sa hs

/-- Open embedding case, fixed off a closed subset of target within its range. -/
theorem delta
    {f : Y → X} (hf : IsOpenEmbedding f)
    {D : Set X} (hd : IsClosed D) (hin : D ⊆ range f)
    (hs : IsLocallyClosed A) (ht : IsLocallyClosed B)
    (same : A \ D = B \ D)
    (hs' : HasEuler A u)
    (sa : HasEuler (f ⁻¹' A) a)
    (ta : HasEuler (f ⁻¹' B) b) :
    HasEuler B (u + (b - a)) :=
  have cov : (univ : Set X) ⊆ range f ∪ Dᶜ := by grind
  (cover_open hf.isOpen_range hd.isOpen_compl).delta hs ht
    ((subset_univ _).trans cov) ((subset_univ _).trans cov) same hs'
    (by rw [← image_preimage_eq_inter_range]; exact hasEuler_image hf.isEmbedding sa)
    (by rw [← image_preimage_eq_inter_range]; exact hasEuler_image hf.isEmbedding ta)

end

end OAI.Topology.AlexanderSpanier.Euler
