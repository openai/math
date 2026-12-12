import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.Topology.CompactGraph

/-!
A cell is a compact set with a specified boundary, identified with a closed ball and its
sphere. The radial construction extends a boundary identification to the whole cell.
-/

namespace OAI.Topology.Cell

noncomputable section
open Set _root_.Topology Metric

abbrev Plane := ℝ × ℝ

abbrev Space3 := Plane × ℝ

abbrev Ball (V : Type*) [NormedAddCommGroup V] := ↥(Metric.closedBall (0 : V) 1)

def ballBoundary {V : Type*} [NormedAddCommGroup V] : Set (Ball V) := {x | ‖x.val‖ = 1}

def center {V : Type*} [NormedAddCommGroup V] : Ball V := ⟨0, by simp⟩

variable {V : Type*} [NormedAddCommGroup V]

theorem isClosed_ballBoundary : IsClosed (ballBoundary : Set (Ball V)) :=
  isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

theorem ball_bound (x : Ball V) : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.prop

theorem not_mem_ballBoundary_iff (x : Ball V) : x ∉ ballBoundary ↔ ‖x.val‖ < 1 :=
  ⟨(lt_of_le_of_ne (ball_bound x) ·), (ne_of_lt ·)⟩

abbrev Disk := Ball Plane

abbrev SquareCircle := ↥(ballBoundary : Set Disk)

instance compactSpace_ballBoundary [ProperSpace V] : CompactSpace ↥(ballBoundary : Set (Ball V)) :=
  isCompact_iff_compactSpace.mp isClosed_ballBoundary.isCompact

end

end OAI.Topology.Cell

namespace OAI.Topology.Cell

open Set Function _root_.Topology TopologicalSpace Metric

noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {U A : Set X} {V B : Set Y} {W : Set Z} {n n' : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev unitBox (E : Type*) [NormedAddCommGroup E] := Metric.closedBall (0 : E) 1

abbrev boxBoundary (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

abbrev ModelSpace (n : ℕ) := Fin n → ℝ

def IsCell (n : ℕ) (C D : Set X) : Prop := D ⊆ C ∧
    ∃ p : CompactGraph (unitBox (ModelSpace n)) C, p.Matches (boxBoundary (ModelSpace n)) D

namespace IsCell

theorem compact (h : IsCell n U A) : IsCompact U := h.2.choose.ran_compact

theorem compact_boundary (h : IsCell n U A) : IsCompact A :=
  (h.2.choose.restrict sphere_subset_closedBall h.1 h.2.choose_spec isClosed_sphere).ran_compact

theorem transfer [T2Space X] (h : IsCell n U A) (sub : B ⊆ V) (p : CompactGraph U V)
    (k : p.Matches A B) :
    IsCell n V B :=
  ⟨sub, h.2.choose.trans p, h.2.choose.matches_trans p h.2.choose_spec k⟩

theorem image [T2Space X] {f : X → Y} (h : IsCell n U A) (c : ContinuousOn f U) (k : InjOn f U) :
    IsCell n (f '' U) (f '' A) := by
  refine h.transfer (image_mono h.1) (CompactGraph.ofContinuousOn h.compact f c rfl k) ?_
  rintro x y t
  obtain ⟨v, rfl⟩ := CompactGraph.ofContinuousOn_rel.mp t
  constructor
  · exact (mem_image_of_mem _ ·)
  rintro ⟨a, m, e⟩
  exact k (h.1 m) v e ▸ m

theorem convex {B : Set E} (dim : Module.finrank ℝ E = n) (h : Convex ℝ B)
    (c : IsCompact B) (k : (interior B).Nonempty) : IsCell n B (frontier B) := by
  let i : E ≃L[ℝ] ModelSpace n :=
    ContinuousLinearEquiv.ofFinrankEq (dim.trans (by simp [ModelSpace]))
  have f : Convex ℝ (i '' B) := h.linear_image (i : E →ₗ[ℝ] ModelSpace n)
  have e : i '' interior B = interior (i '' B) := i.toHomeomorph.image_interior _
  have d : IsCompact (i '' B) := c.image i.continuous
  obtain ⟨g, -, ht, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    f (show (interior (i '' B)).Nonempty from e ▸ k.image _) d.isBounded
  rw [d.isClosed.closure_eq] at ht
  let G := i.toHomeomorph.trans g
  have m : G '' B = unitBox (ModelSpace n) := by
    change (⇑g ∘ ⇑i) '' B = _; rw [Set.image_comp]; exact ht
  have l : G '' frontier B = boxBoundary (ModelSpace n) := by
    rw [Homeomorph.image_frontier, m, unitBox, frontier_closedBall _ one_ne_zero]
  let p := CompactGraph.ofContinuousOn c G G.continuous.continuousOn m G.injective.injOn
  refine ⟨c.isClosed.frontier_subset, p.symm, p.matches_symm ?_⟩
  rintro x y t
  obtain ⟨-, rfl⟩ := CompactGraph.ofContinuousOn_rel.mp (show p.rel x y from t)
  rw [← l, G.injective.mem_set_image]

theorem unitBox_of_finrank (dim : Module.finrank ℝ E = n) :
    IsCell n (unitBox E) (boxBoundary E) := by
  have h : 0 ∈ interior (unitBox E) := by rw [unitBox, interior_closedBall _ one_ne_zero]; simp
  rw [show boxBoundary E = frontier (unitBox E) from (frontier_closedBall _ one_ne_zero).symm]
  exact convex dim (convex_closedBall ..) (isCompact_closedBall ..) ⟨0, h⟩

theorem ball (dim : Module.finrank ℝ E = n) : IsCell n (univ : Set (Ball E)) ballBoundary := by
  let p :=
    CompactGraph.ofContinuousOn (X := Ball E) isCompact_univ Subtype.val
      continuous_subtype_val.continuousOn
    (show Subtype.val '' (univ : Set (Ball E)) = unitBox E from by change Subtype.val '' (univ : Set (unitBox E)) = _; rw [image_univ, Subtype.range_coe])
    Subtype.val_injective.injOn
  apply (unitBox_of_finrank dim).transfer (subset_univ _) p.symm (p.matches_symm ?_)
  rintro x y h
  obtain ⟨-, rfl⟩ := CompactGraph.ofContinuousOn_rel.mp (show p.rel x y from h)
  exact mem_sphere_zero_iff_norm.symm

/-- The product of two cells is a cell with boundary the union of the two product faces. -/
theorem prod (h : IsCell n U A) (k : IsCell n' V B) :
    IsCell (n + n') (U ×ˢ V) ((A ×ˢ V) ∪ (U ×ˢ B)) := by
  let C : Set (ModelSpace n × ModelSpace n') := unitBox (ModelSpace n) ×ˢ unitBox (ModelSpace n')
  let p := h.2.choose
  let q := k.2.choose
  have a : IsCell (n+n') C (boxBoundary _) := by
    unfold C; unfold unitBox; rw [closedBall_prod_same]; apply unitBox_of_finrank (E := ModelSpace n × ModelSpace n')
    simp [ModelSpace]
  apply a.transfer (union_subset (prod_mono h.1 Subset.rfl) (prod_mono Subset.rfl k.1)) (p.prod q)
  unfold boxBoundary; rw [sphere_prod]
  exact (p.prod q).matches_union (p.matches_prod q h.2.choose_spec q.matches_all)
    (p.matches_prod q p.matches_all k.2.choose_spec)

omit [FiniteDimensional ℝ E] in
private theorem norm_ray (x : E) (t : ℝ) (h : x ∈ boxBoundary E) (b : 0 ≤ t) : ‖t • x‖ = t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b, mem_sphere_zero_iff_norm.mp h, mul_one]

private def radial (p : CompactGraph (boxBoundary E) (boxBoundary E)) (x y : E) := x = 0 ∧ y = 0 ∨
    ∃ a b : E, p.rel a b ∧ ∃ t ∈ Icc (0 : ℝ) 1, x = t • a ∧ y = t • b

omit [FiniteDimensional ℝ E] in
private theorem radial_norm_eq {p : CompactGraph (boxBoundary E) (boxBoundary E)} {x y : E}
    (h : radial p x y) :
    ‖x‖ = ‖y‖ := by
  rcases h with ⟨rfl,rfl⟩|⟨a,b,r,t,ht,rfl,rfl⟩; rfl
  exact (norm_ray _ _ (p.mem_dom r) ht.1).trans (norm_ray _ _ (p.mem_ran r) ht.1).symm

omit [FiniteDimensional ℝ E] in
private theorem radial_symm {p : CompactGraph (boxBoundary E) (boxBoundary E)} {x y : E} :
    radial p.symm y x ↔ radial p x y := by
  unfold radial
  apply or_congr and_comm; constructor
  all_goals rintro ⟨a, b, h, t, u, r, s⟩; exact ⟨b, a, h, t, u, s, r⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_radial {p : CompactGraph (boxBoundary E) (boxBoundary E)} {x : E} :
    (∃ y, radial p x y) ↔ x ∈ unitBox E := by
  constructor
  · rintro ⟨y, ⟨rfl,rfl⟩|⟨a,b,h,t,u,rfl,rfl⟩⟩
    · simp [unitBox]
    exact mem_closedBall_zero_iff.mpr (le_of_eq_of_le (norm_ray _ _ (p.mem_dom h) u.1) u.2)
  intro u
  rcases eq_or_ne x 0 with rfl|m; exact ⟨0, Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨b, k⟩ := p.dom.mpr (show ‖x‖⁻¹ • x ∈ boxBoundary E from mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr m)]))
  exact ⟨_, Or.inr ⟨_, b, k, ‖x‖, ⟨norm_nonneg _, mem_closedBall_zero_iff.mp u⟩,
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr m) x).symm, rfl⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem radial_unique {p : CompactGraph (boxBoundary E) (boxBoundary E)} {x a b : E}
    (h : radial p x a) (k : radial p x b) : a = b := by
  by_cases v : ‖x‖ = 0
  · rw [norm_eq_zero.mp ((radial_norm_eq h).symm.trans v), norm_eq_zero.mp
        ((radial_norm_eq k).symm.trans v)]
  rcases h with ⟨m,r⟩|⟨A,y,q,t,tt,h,rfl⟩; exact (v (m ▸ norm_zero)).elim
  rcases k with ⟨m,r⟩|⟨B,w,r,u,ut,k,rfl⟩; exact (v (m ▸ norm_zero)).elim
  have g : ‖x‖ = t := (congrArg Norm.norm h).trans (norm_ray _ _ (p.mem_dom q) tt.1)
  obtain rfl : u = t := ((congrArg _ k).trans (norm_ray _ _ (p.mem_dom r) ut.1)).symm.trans g

  rw [p.right_unique q (show p.rel A w from
    (smul_right_injective E (show u ≠ 0 from g ▸ v) (k.symm.trans h)) ▸ r)]

omit [FiniteDimensional ℝ E] in
private theorem extend_box (p : CompactGraph (boxBoundary E) (boxBoundary E)) :
    ∃ q : CompactGraph (unitBox E) (unitBox E), q.Enlarges p := by
  refine ⟨{
    rel := radial p
    compact := ?_
    dom := exists_radial
    ran := ?_
    eq_iff := fun u v => ⟨fun e => radial_unique (e ▸ u) v, fun e =>
      radial_unique (p := p.symm) (e ▸ radial_symm.mpr u) (radial_symm.mpr v)⟩
  }, fun ⟨x, y⟩ h => Or.inr ⟨x, y, h, 1, ⟨zero_le_one, le_rfl⟩, (one_smul ℝ _).symm, (one_smul ℝ _).symm⟩⟩
  · let f (x : (E × E) × ℝ) := x.2 • x.1
    have e : {r : E × E | radial p r.1 r.2} = {(0,0)} ∪ f '' (p.graph ×ˢ Icc (0:ℝ) 1) := by
      ext ⟨x, y⟩
      apply or_congr (show (x = 0 ∧ y = 0) ↔ (x, y) = (0, 0) from by simp)
      constructor
      · rintro ⟨a, b, h, z, u, rfl, rfl⟩; exact ⟨((a, b), z), ⟨h, u⟩, rfl⟩
      rintro ⟨⟨⟨a, b⟩, t⟩, ⟨h, u⟩, e⟩; exact ⟨a, b, h, t, u, congrArg Prod.fst e.symm, congrArg Prod.snd e.symm⟩
    rw [e]; exact isCompact_singleton.union ((p.compact.prod isCompact_Icc).image (by unfold f; fun_prop))
  · simp_rw [← radial_symm (p := p)]; exact exists_radial

/-- Extend a boundary homeomorphism over two cells of the same dimension. -/
theorem extend [T2Space X] [T2Space Y] (a : IsCell n U A) (b : IsCell n V B)
    (e : CompactGraph A B) :
    ∃ p : CompactGraph U V, p.Enlarges e := by
  obtain ⟨aA, f, hf⟩ := a
  obtain ⟨bB, g, hg⟩ := b
  let F := f.restrict sphere_subset_closedBall aA hf isClosed_sphere
  let G := g.restrict sphere_subset_closedBall bB hg isClosed_sphere
  obtain ⟨K, L⟩ := extend_box ((F.trans e).trans G.symm)
  refine ⟨(f.symm.trans K).trans g, fun ⟨x, y⟩ r => ?_⟩
  obtain ⟨u, v⟩ := F.ran.mpr (e.mem_dom (show e.rel x y from r))
  obtain ⟨t, w⟩ := G.ran.mpr (e.mem_ran (show e.rel x y from r))
  exact ⟨t, ⟨u, (show f.rel u x ∧ _ from v).1,
    L.maps (show ((F.trans e).trans G.symm).rel u t from ⟨y, ⟨x, v, r⟩, w⟩)⟩, (show g.rel t y ∧ _ from w).1⟩

variable [T2Space X] in
theorem subtype (d : IsCell n U A) :
    IsCell n (univ : Set (↥U)) (Subtype.val ⁻¹' A) := by
  let := isCompact_iff_compactSpace.mp d.compact
  let T := CompactGraph.ofContinuousOn (isCompact_univ (X := ↥U)) Subtype.val
    continuous_subtype_val.continuousOn (by simp : Subtype.val '' (univ : Set (↥U)) = U)
    Subtype.val_injective.injOn
  refine d.transfer (subset_univ _) T.symm (T.matches_symm ?_)
  rintro x y k
  obtain ⟨v, rfl⟩ := CompactGraph.ofContinuousOn_rel.mp (show T.rel x y from k)
  rfl

end IsCell

end

end OAI.Topology.Cell
