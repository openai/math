module

public import OAI.NumberTheory.Langlands.CompactLieBasic
public import OAI.NumberTheory.Langlands.LieAlg.LieSubgroup
public import OAI.NumberTheory.Langlands.LieInstance

/-!
# Lie algebras of closed subgroups
-/

open Topology Filter

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LieAlg

open Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]

lemma mem_tangent_iff {S : Subgroup G} [IsClosed (S : Set G)] {x : LieAlg G} :
    x ∈ tangent S ↔ ∀ t : ℝ, exp (t • x) ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ t
    change exp (t • map S.subtypeₜ y) ∈ S
    rw [← map_smul, exp_map]
    exact Subtype.prop _
  · intro h
    obtain ⟨y, hy⟩ := exists_exp_smul ((expParam x).codRestrict S (fun _ ↦ h _))
    refine ⟨y, ?_⟩
    change map S.subtypeₜ y = x
    refine eq_of_exp_smul (fun t ↦ ?_)
    rw [← map_smul, exp_map, ← hy]
    rfl

lemma exp_mem {S : Subgroup G} [IsClosed (S : Set G)] {x : LieAlg G} (h : x ∈ tangent S) :
    exp x ∈ S := by simpa only [one_smul] using mem_tangent_iff.mp h 1

/-- Inclusion identifies the Lie algebra with the tangent. -/
@[expose] def tangentEquiv (S : Subgroup G) [IsClosed (S : Set G)] : LieAlg S ≃ₗ⁅ℝ⁆ tangent S :=
  LieEquiv.ofInjective _ (map_injective _ Subtype.val_injective)

@[simp] lemma coe_tangentEquiv (S : Subgroup G) [IsClosed (S : Set G)] (x : LieAlg S) :
    (tangentEquiv S x).val = map S.subtypeₜ x := rfl

lemma exp_mem_connectedComponentOfOne (x : LieAlg G) :
    exp x ∈ Subgroup.connectedComponentOfOne G :=
  (isPreconnected_range continuous_exp).subset_connectedComponent ⟨0, exp_zero⟩
    (Set.mem_range_self x)

variable (G) in
lemma generated_exp :
    Subgroup.closure (Set.range exp) = Subgroup.connectedComponentOfOne G := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact exp_mem_connectedComponentOfOne x
  · let H := Subgroup.closure (Set.range (exp (G := G)))
    have ho : IsOpen (H : Set G) := by
      apply H.isOpen_of_mem_nhds (g := 1)
      rw [← map_nhds_exp]
      exact mem_of_superset (range_mem_map ..) Subgroup.subset_closure
    exact isPreconnected_connectedComponent.subset_isClopen ⟨H.isClosed_of_isOpen ho, ho⟩
      ⟨1, mem_connectedComponent, H.one_mem⟩

variable (G) in
lemma generated_exp_eq_top [ConnectedSpace G] :
    Subgroup.closure (Set.range (exp (G := G))) = ⊤ := by
  rw [generated_exp]
  exact top_unique fun _ _ ↦ (isPreconnected_univ.subset_connectedComponent
    (Set.mem_univ 1)) (Set.mem_univ _)

lemma tangent_connectedComponentOfOne :
    tangent (Subgroup.connectedComponentOfOne G) = ⊤ := by
  have : IsClosed (Subgroup.connectedComponentOfOne G : Set G) :=
    isClosed_connectedComponent
  exact top_unique fun _ _ ↦ mem_tangent_iff.mpr fun _ ↦ exp_mem_connectedComponentOfOne _

lemma tangent_le {S T : Subgroup G} [IsClosed (S : Set G)] [IsClosed (T : Set G)]
    (h : S ≤ T) : tangent S ≤ tangent T :=
  fun _ hx ↦ mem_tangent_iff.mpr fun _ ↦ h (mem_tangent_iff.mp hx _)

lemma generated_exp_tangent (S : Subgroup G) [IsClosed (S : Set G)] [ConnectedSpace S] :
    Subgroup.closure (exp '' (tangent S : Set (LieAlg G))) = S := by
  let T := Subgroup.closure (exp '' (tangent S : Set (LieAlg G)))
  have h : ⊤ ≤ T.comap S.subtype := by
    rw [← generated_exp_eq_top, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact Subgroup.subset_closure ⟨_, map_subtype_mem_tangent S x, exp_map _ x⟩
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (fun g hg ↦ h (x := ⟨g, hg⟩) trivial)
  rintro _ ⟨x, hx, rfl⟩
  exact exp_mem hx

lemma tangent_le_iff {S T : Subgroup G} [IsClosed (S : Set G)] [IsClosed (T : Set G)]
    [ConnectedSpace S] : tangent S ≤ tangent T ↔ S ≤ T := by
  refine ⟨fun h ↦ ?_, tangent_le⟩
  rw [← generated_exp_tangent S, Subgroup.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  exact exp_mem (h hx)

lemma Ad_eq_iff_commute (g : G) (x : LieAlg G) :
    Ad g x = x ↔ ∀ t : ℝ, Commute g (exp (t • x)) := by
  constructor
  · intro h t
    have : exp (Ad g (t • x)) = exp (t • x) := by rw [map_smul, h]
    rwa [exp_Ad, mul_inv_eq_iff_eq_mul] at this
  · intro h
    exact eq_of_exp_smul fun t ↦ by rw [← map_smul, exp_Ad, mul_inv_eq_iff_eq_mul]; exact h t

lemma lie_eq_zero_iff (x y : LieAlg G) :
    ⁅x, y⁆ = 0 ↔ ∀ t : ℝ, Ad (exp (t • x)) y = y := by
  constructor
  · intro h t
    exact Ad_exp_of_commute (by rw [smul_lie, h, smul_zero])
  · intro h
    exact (hasDerivAt_Ad_exp x y).unique (by simp_rw [h]; exact hasDerivAt_const _ _)

lemma mem_tangent_centralizer_iff {s : Set G} {x : LieAlg G} :
    x ∈ tangent (Subgroup.centralizer s) ↔ ∀ g ∈ s, Ad g x = x := by
  have : IsClosed (Subgroup.centralizer s : Set G) := Set.isClosed_centralizer _
  simp_rw [mem_tangent_iff, Subgroup.mem_centralizer_iff, Ad_eq_iff_commute]
  exact ⟨fun h g hg t ↦ h t g hg, fun h t g hg ↦ h g hg t⟩

lemma mem_centralizer_iff {S : Subgroup G} [IsClosed (S : Set G)] [ConnectedSpace S]
    {g : G} : g ∈ Subgroup.centralizer (S : Set G) ↔
      ∀ x ∈ tangent S, Ad g x = x := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h x hx
    exact (Ad_eq_iff_commute ..).mpr fun t ↦ (h _ (mem_tangent_iff.mp hx t)).symm
  · intro h s hs
    have hh : S ≤ Subgroup.centralizer {g} := by
      rw [← generated_exp_tangent S, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩ g' rfl
      rw [← mul_inv_eq_iff_eq_mul, ← exp_Ad, h x hx]
    exact (hh hs g rfl).symm

lemma Ad_eq_id_iff [ConnectedSpace G] (g : G) :
    (∀ x, Ad g x = x) ↔ g ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h s
    have hh : ⊤ ≤ Subgroup.centralizer {g} := by
      rw [← generated_exp_eq_top, Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩ g' rfl
      rw [← mul_inv_eq_iff_eq_mul, ← exp_Ad, h]
    exact (hh trivial g rfl).symm
  · intro h x
    exact (Ad_eq_iff_commute ..).mpr fun _ ↦ (h _).symm

lemma Ad_maps_tangent {g : G} {S T : Subgroup G} [IsClosed (S : Set G)]
    [IsClosed (T : Set G)] (h : ∀ s ∈ S, g * s * g⁻¹ ∈ T) :
    ∀ x ∈ tangent S, Ad g x ∈ tangent T := by
  intro x hx
  refine mem_tangent_iff.mpr fun t ↦ ?_
  rw [← map_smul, exp_Ad]
  exact h _ (mem_tangent_iff.mp hx t)

variable {H : Type*} [Group H] [TopologicalSpace H] [IsMatrixLie H]

lemma maps_tangent (f : G →ₜ* H) {S : Subgroup G} {T : Subgroup H}
    [IsClosed (S : Set G)] [IsClosed (T : Set H)] (h : ∀ s ∈ S, f s ∈ T) :
    ∀ x ∈ tangent S, map f x ∈ tangent T := by
  intro x hx
  refine mem_tangent_iff.mpr fun t ↦ ?_
  rw [← map_smul, exp_map]
  exact h _ (mem_tangent_iff.mp hx t)

lemma image_tangent (f : G →ₜ* H) {S : Subgroup G} {T : Subgroup H}
    [IsClosed (S : Set G)] [IsClosed (T : Set H)] (h : f '' S = (T : Set H)) :
    map f '' (tangent S : Set (LieAlg G)) = ↑(tangent T) := by
  have hm : ∀ s ∈ S, f s ∈ T := fun s hs ↦ h.subset ⟨s, hs, rfl⟩
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ ↦ maps_tangent f hm _)) ?_
  let φ := (f.comp S.subtypeₜ).codRestrict T (fun s ↦ hm s s.prop)
  have hφ : Function.Surjective φ := by
    intro t
    obtain ⟨s, hs, he⟩ := h.symm.subset t.prop
    exact ⟨⟨s, hs⟩, Subtype.ext he⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := map_surjective φ hφ y
  refine ⟨_, map_subtype_mem_tangent S x, ?_⟩
  change (map f).comp (map S.subtypeₜ) x = (map T.subtypeₜ).comp (map φ) x
  rw [← map_comp, ← map_comp]
  rfl

end OAI.NumberTheory.Langlands.LieAlg
