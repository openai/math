module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Logic.Small.Basic
import Mathlib.Algebra.Group.Shrink
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Instances.Shrink

/-!
# Small closed subgroups containing prescribed small sets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Topology TopologicalSpace

/-- Small closed subgroup. -/
structure Piece (G : Type 1) [Group G] [TopologicalSpace G] where
  H : Type
  [group : Group H]
  [topo : TopologicalSpace H]
  inc : H →ₜ* G
  emb : IsClosedEmbedding inc

namespace Piece

attribute [instance] group topo

variable {G : Type 1} [Group G] [TopologicalSpace G] (B : Piece G)

instance [IsTopologicalGroup G] : IsTopologicalGroup B.H :=
  B.emb.isInducing.isTopologicalGroup B.inc

instance [MetrizableSpace G] : MetrizableSpace B.H :=
  B.emb.isEmbedding.metrizableSpace

instance [T2Space G] : T2Space B.H := B.emb.isEmbedding.t2Space

instance [CompactSpace G] : CompactSpace B.H := B.emb.compactSpace

def subgroup : Subgroup G := B.inc.toMonoidHom.range

theorem inc_mem (g : B.H) : B.inc g ∈ B.subgroup := ⟨g, rfl⟩

theorem inj : Function.Injective B.inc := B.emb.injective

theorem lift {M : Type} [TopologicalSpace M] (f : C(M, G)) (h : ∀ x, f x ∈ B.subgroup) :
    ∃ g : C(M, B.H), ∀ x, B.inc (g x) = f x := by
  change ∀ x, ∃ a, B.inc a = f x at h
  choose g hg using h
  refine ⟨⟨g, B.emb.isInducing.continuous_iff.mpr ?_⟩, hg⟩
  exact f.continuous.congr fun x => (hg x).symm

theorem liftHom {K : Type} [Group K] [TopologicalSpace K]
    (φ : K →ₜ* G) (h : ∀ x, φ x ∈ B.subgroup) :
    ∃ ψ : K →ₜ* B.H, ∀ x, B.inc (ψ x) = φ x := by
  obtain ⟨f, hf⟩ := B.lift φ.toContinuousMap h
  change ∀ x, B.inc (f x) = φ x at hf
  exact ⟨{
    toFun := f
    continuous_toFun := f.continuous
    map_one' := B.inj (by rw [hf, map_one, map_one])
    map_mul' := fun x y => B.inj (by rw [hf, map_mul, map_mul, hf, hf]) }, hf⟩

private theorem shrink (S : Subgroup G) (h : IsClosed (S : Set G)) [Small.{0} S] :
    ∃ B : Piece G, S ≤ B.subgroup := by
  let e := (Shrink.homeomorph.{0} S).symm
  let m : Shrink.{0} S ≃* S := Shrink.mulEquiv
  let f : Shrink.{0} S →ₜ* G := {
    toMonoidHom := S.subtype.comp m.toMonoidHom
    continuous_toFun := continuous_subtype_val.comp e.continuous }
  refine ⟨{
    H := Shrink.{0} S
    inc := f
    emb := h.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding }, ?_⟩
  exact fun x hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

-- A point in the closure is determined by traces of its open neighborhoods.
private theorem bound {M : Type 1} [TopologicalSpace M] [T2Space M] {I : Type}
    (f : I → M) : Small.{0} (closure (Set.range f)) := by
  let traces (x : closure (Set.range f)) : Set (Set I) :=
    {s | ∃ U : Set M, IsOpen U ∧ x.val ∈ U ∧ f ⁻¹' U = s}
  apply small_of_injective (f := traces)
  intro x y h
  ext
  by_contra ne
  obtain ⟨U, V, oU, oV, hx, hy, d⟩ := t2_separation ne
  have : f ⁻¹' U ∈ traces y := h ▸ (show _ ∈ traces x from ⟨U, oU, hx, rfl⟩)
  obtain ⟨W, oW, hw, e⟩ := this
  obtain ⟨_, ⟨hv, hw⟩, i, rfl⟩ := mem_closure_iff.mp y.2 _ (oV.inter oW) ⟨hy, hw⟩
  exact Set.disjoint_left.mp d (show i ∈ f ⁻¹' U from e.le hw) hv

/-- Any small family fits inside a Piece. -/
theorem exists_containing [IsTopologicalGroup G] [T2Space G]
    {I : Type} (f : I → G) :
    ∃ B : Piece G, ∀ i, f i ∈ B.subgroup := by
  let S := (FreeGroup.lift f).range
  have : Small.{0} S.topologicalClosure := bound (FreeGroup.lift f)
  obtain ⟨B, h⟩ := shrink _ S.isClosed_topologicalClosure
  exact ⟨B, fun i => h (S.le_topologicalClosure ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩)⟩

end Piece
end OAI.NumberTheory.Langlands.FundamentalCurve.Large
