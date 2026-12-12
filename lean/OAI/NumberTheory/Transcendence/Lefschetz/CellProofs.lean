module

public import OAI.NumberTheory.Transcendence.Lefschetz.Over
public import OAI.NumberTheory.Transcendence.Lefschetz.Local
public import OAI.NumberTheory.Transcendence.Lefschetz.Rigid
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
import OAI.NumberTheory.Transcendence.Lefschetz.ProbeRetract
import OAI.NumberTheory.Transcendence.Lefschetz.LocalProof
import OAI.NumberTheory.Transcendence.Geo.Betti.Interior
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Using termwise criteria for cellular cohomology

Assembly proofs for two Betti topology nodes.
-/

open CategoryTheory CategoryTheory.Functor Set Topology

namespace OAI.NumberTheory.Transcendence

open Betti Betti.SpaceOver

universe v u
variable {C : Type u} [Category.{v} C]

namespace Cell

public theorem qiso_natCS (X : Cell C) (A : Type) [AddCommGroup A]
    {F G : C ⥤ TopCat.{0}} (f : F ⟶ G)
    (h : ∀ i, (Betti.pull A (f.app (X.X i)).hom).Qiso) :
    (X.natCS A f).Qiso :=
  X.qiso_cohNat h

public theorem natS_bijective (X : Cell C) (R : Type) [Ring R]
    {F G : C ⥤ TopCat.{0}} (f : F ⟶ G)
    (h : ∀ i, (Betti.pull R (f.app (X.X i)).hom).Qiso) (n : ℤ) :
    Function.Bijective (X.natS R n f) :=
  X.qiso_natCS R f h n

end Cell

public theorem Betti.StiffTopology.assemblyStep : StiffTopology where
  rigid_of_embedding := rigid_embedding_proof
  rigid_constant := rigid_constant_proof
  termwise X h := by
    constructor
    intro R _ i _ _ _ _ f t ht _ eq
    rw [Cell.evS_def]
    exact X.natS_bijective R _ (fun j => (h j).qiso R f t ht eq) i

variable {B : Type} [TopologicalSpace B]

namespace Betti

public theorem cart_interior (A : Type) [AddCommGroup A]
    {X Y D E : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace D] [TopologicalSpace E]
    (u : C(D, X)) (v : C(E, Y)) (f : C(X, Y)) (g : C(D, E))
    (hc : TopCart u g f v)
    (hv : IsEmbedding v) (hf : IsEmbedding f)
    (h : ∀ y, y ∈ interior (range v) ∨ y ∈ interior (range f)) :
    Cx.IsCart (pull A v) (pull A f) (pull A g) (pull A u) :=
  ⟨by rw [← pull_comp, ← pull_comp, show f.comp u = v.comp g from ContinuousMap.ext hc.comm],
    relPull_interior u v f g hc hv hf h⟩

namespace SpaceOver

attribute [local implicit_reducible] onSet

private noncomputable abbrev onPull (X : SpaceOver B) (A : Type) [AddCommGroup A] {s t : Set B}
    (h : s ⊆ t) := pull A ((onSetMap h).app X).hom

private theorem cart_onSet (X : SpaceOver B) (A : Type) [AddCommGroup A]
    (s t : Set B)
    (h : ∀ b : ↥(s ∪ t), b ∈ interior (Subtype.val ⁻¹' s) ∨ b ∈ interior (Subtype.val ⁻¹' t)) :
    Cx.IsCart (onPull X A (subset_union_left (s := s) (t := t)))
      (onPull X A subset_union_right) (onPull X A inter_subset_left)
      (onPull X A inter_subset_right) := by
  have rg {u v : Set B} (h : u ⊆ v) :
      range ((onSetMap h).app X).hom = X.onSetπ v ⁻¹' (Subtype.val ⁻¹' u) :=
    range_onSetMap X h
  refine cart_interior _ _ _ _ _ ?_ (isEmbedding_onSetMap ..) (isEmbedding_onSetMap ..) ?_
  · refine TopCart.of_isEmbedding (isEmbedding_onSetMap ..) (isEmbedding_onSetMap ..)
      (ContinuousMap.continuous _) (fun _ ↦ rfl) ?_
    rw [rg, rg]
    exact fun y hy ↦ ⟨hy, y.property⟩
  · rw [rg, rg]
    exact fun y ↦ (h (X.onSetπ _ y)).imp
      (fun hy ↦ preimage_interior_subset_interior_preimage (X.onSetπ _).continuous hy)
      (fun hy ↦ preimage_interior_subset_interior_preimage (X.onSetπ _).continuous hy)

end SpaceOver
end Betti

namespace Cell

namespace OverSet

public theorem isCart_res (X : Cell C) (D : C ⥤ SpaceOver B) (A : Type) [AddCommGroup A]
    (s t : Set B)
    (h : ∀ b : ↥(s ∪ t), b ∈ interior (Subtype.val ⁻¹' s) ∨ b ∈ interior (Subtype.val ⁻¹' t)) :
    Cx.IsCart (res X D A (subset_union_left (s := s) (t := t))) (res X D A subset_union_right)
      (res X D A inter_subset_left) (res X D A inter_subset_right) :=
  X.isCart_cohNat_global fun _ ↦ cart_onSet _ _ _ _ h

end OverSet

public theorem LocalVanishing.assemblyStep : LocalVanishing.{v,u} where
  vanish X D A _ n h := by
    refine OverSet.vanish_of_local ?_ h
    intro s t os ot i hst
    have c := OverSet.isCart_res X D A s t (by
      rw [(os.preimage continuous_subtype_val).interior_eq,
          (ot.preimage continuous_subtype_val).interior_eq]
      exact fun b ↦ b.property)
    exact (c.qiso i).injective.subsingleton

end Cell
end OAI.NumberTheory.Transcendence
