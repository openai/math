module

public import OAI.NumberTheory.Langlands.LAG.Zariski
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Topology induced by coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG


open Topology TopologicalSpace

section Def

variable (k : Type) [Field k] [TopologicalSpace k] (X : Type*) [Coord k X]

/-- The topology induced by all coordinate functions. -/
@[instance_reducible]
def coordTopology : TopologicalSpace X :=
  induced (fun x p => point k x p) inferInstance

/-- The topology on `X` is the one induced by its coordinates. -/
class CompatibleTopology [t : TopologicalSpace X] : Prop where
  eq : t = coordTopology k X

instance : @CompatibleTopology k _ _ X _ (coordTopology k X) := by
  let := coordTopology k X
  exact ⟨rfl⟩

variable {X} {Y : Type*} [TopologicalSpace Y]

lemma continuous_coordTopology_rng {f : Y → X} :
    Continuous[_, coordTopology k X] f ↔
      ∀ p : X → k, Regular k p → Continuous (p ∘ f) := by
  rw [coordTopology, continuous_induced_rng, continuous_pi_iff]
  exact ⟨fun h _ hp => h ⟨_, hp.mem⟩, fun h p => h _ (regular_iff_mem.mpr p.property)⟩

variable [TopologicalSpace X]

lemma compatibleTopology_iff :
    CompatibleTopology k X ↔
    (∀ p : X → k, Regular k p → Continuous p) ∧
      Continuous[coordTopology k X, _] (@id X) := by
  change _ ↔ (∀ p : X → k, Regular k p → Continuous (p ∘ id)) ∧ _
  rw [← continuous_coordTopology_rng k, continuous_iff_le_induced, continuous_iff_le_induced,
    @induced_id, @induced_id, ← le_antisymm_iff]
  exact ⟨fun h => h.eq, fun h => ⟨h⟩⟩

variable [CompatibleTopology k X]

lemma continuous_iff_regular {f : Y → X} :
    Continuous f ↔ ∀ p : X → k, Regular k p → Continuous (p ∘ f) := by
  rw [CompatibleTopology.eq (k := k) (X := X), continuous_coordTopology_rng]

variable {k}

lemma Regular.continuous_scalar {p : X → k} (hp : Regular k p) : Continuous p :=
  (continuous_iff_regular k).mp continuous_id _ hp

lemma Regular.continuous [Coord k Y] [CompatibleTopology k Y] {f : Y → X}
    (hf : Regular k f) : Continuous f :=
  (continuous_iff_regular k).mpr fun _ hp => (hp.comp hf).continuous_scalar

omit [TopologicalSpace Y] in
lemma Regular.continuous_coordTopology [Coord k Y] {f : Y → X}
    (hf : Regular k f) : Continuous[coordTopology k Y, _] f := by
  let := coordTopology k Y
  exact hf.continuous

variable (k X) in
lemma isEmbedding_point :
    IsEmbedding (fun (x : X) p => point k x p) :=
  ⟨⟨CompatibleTopology.eq (k := k)⟩, fun _ _ h =>
    point_injective k (DFunLike.coe_injective h)⟩

variable (k X) in
lemma CompatibleTopology.t2Space [T2Space k] : T2Space X :=
  (isEmbedding_point k X).t2Space

lemma ZClosed.isClosed [T1Space k] {s : Set X} (h : ZClosed k s) : IsClosed s := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  refine h (mem_zClosure_iff.mpr fun p hp hs => ?_)
  exact closure_minimal (t := p ⁻¹' {0}) hs
    (isClosed_singleton.preimage hp.continuous_scalar) hx

lemma zDense_of_dense [T1Space k] {s : Set X} (h : Dense s) : ZDense k s :=
  Set.eq_univ_of_univ_subset (h.closure_eq ▸ closure_minimal subset_zClosure
    zClosed_zClosure.isClosed)

end Def

section Instances

variable {k : Type} [Field k] [TopologicalSpace k]
  {X Y : Type*} [Coord k X] [Coord k Y] [TopologicalSpace X] [TopologicalSpace Y]

lemma compatibleTopology_of_induced [CompatibleTopology k Y] {i : X → Y}
    (ht : IsInducing i) (hi : coord k X = (coord k Y).map (precomp k i)) :
    CompatibleTopology k X := by
  rw [compatibleTopology_iff]
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [regular_iff_mem, hi] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (regular_iff_mem.mpr hq).continuous_scalar.comp ht.continuous
  · rw [@IsInducing.continuous_iff _ _ _ _ _ _ (coordTopology k X) _ ht]
    exact (regular_of_induced hi).continuous_coordTopology

instance [CompatibleTopology k X] {p : X → Prop} :
    CompatibleTopology k (Subtype p) :=
  compatibleTopology_of_induced (i := Subtype.val) ⟨rfl⟩ rfl

variable [IsTopologicalRing k]

/-- Continuous functions as subalgebra to check continuity of all coordinates
on algebra generators. -/
def continuousAlgebra (k : Type) (X : Type*) [Field k] [TopologicalSpace k] [TopologicalSpace X]
    [IsTopologicalRing k] : Subalgebra k (X → k) where
  carrier := {f | Continuous f}
  add_mem' := Continuous.add
  mul_mem' := Continuous.mul
  algebraMap_mem' _ := continuous_const

omit [Coord k X] in
lemma le_continuousAlgebra_of_pull [CompatibleTopology k Y] {f : X → Y}
    (hf : Continuous f) :
    (coord k Y).map (precomp k f) ≤ continuousAlgebra k X :=
  Subalgebra.map_le.mpr fun _ hp => (regular_iff_mem.mpr hp).continuous_scalar.comp hf

lemma compatibleTopology_iff_le :
    CompatibleTopology k X ↔
      coord k X ≤ continuousAlgebra k X ∧ Continuous[coordTopology k X, _] (@id X) := by
  rw [compatibleTopology_iff]
  simp only [regular_iff_mem]
  exact and_congr_left' (iff_of_eq <| by rfl)

omit [TopologicalSpace X] [IsTopologicalRing k] in
lemma Regular.continuous_coordTopology_scalar {p : X → k} (hp : Regular k p) :
    Continuous[coordTopology k X, _] p := by
  let := coordTopology k X
  exact hp.continuous_scalar

instance : CompatibleTopology k k := by
  rw [compatibleTopology_iff_le]
  exact ⟨Algebra.adjoin_le (Set.singleton_subset_iff.mpr continuous_id),
    regular_id.continuous_coordTopology_scalar⟩

instance [CompatibleTopology k X] [CompatibleTopology k Y] :
    CompatibleTopology k (X × Y) := by
  rw [compatibleTopology_iff_le]
  exact ⟨sup_le (le_continuousAlgebra_of_pull continuous_fst)
      (le_continuousAlgebra_of_pull continuous_snd),
    @Continuous.prodMk _ _ _ _ _ (coordTopology k _) _ _
      regular_fst.continuous_coordTopology regular_snd.continuous_coordTopology⟩

instance {ι : Type*} {X : ι → Type*} [∀ i, Coord k (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, CompatibleTopology k (X i)] :
    CompatibleTopology k (∀ i, X i) := by
  rw [compatibleTopology_iff_le]
  exact ⟨iSup_le fun i => le_continuousAlgebra_of_pull (continuous_apply i),
    @continuous_pi _ _ _ (coordTopology k _) _ _ fun i =>
      (regular_apply i).continuous_coordTopology⟩

instance [CompatibleTopology k X] {m n : Type*} :
    CompatibleTopology k (Matrix m n X) :=
  inferInstanceAs (CompatibleTopology k (m → n → X))

instance [CompatibleTopology k X] [Monoid X] : CompatibleTopology k Xˣ := by
  refine compatibleTopology_of_induced (i := fun x => (x.val, x⁻¹.val)) ?_ rfl
  exact (IsInducing.id.prodMap MulOpposite.opHomeomorph.symm.isInducing).comp
    Units.isEmbedding_embedProduct.isInducing

variable (k X) in
lemma CompatibleTopology.isTopologicalGroup [CompatibleTopology k X]
    [Group X] [RegularGroup k X] : IsTopologicalGroup X where
  continuous_mul := (RegularMul.mul (k := k)).continuous
  continuous_inv := (RegularGroup.inv (k := k)).continuous

end Instances

end OAI.NumberTheory.Langlands.LAG
