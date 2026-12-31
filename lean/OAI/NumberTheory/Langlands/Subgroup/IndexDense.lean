module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.Index

/-! Index of a preimage under a homomorphism with dense range. -/

public section

namespace OAI.NumberTheory.Langlands.Subgroup
open _root_.Subgroup

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]

theorem index_comap_of_denseRange (N : Subgroup G) (hN : IsOpen (N : Set G))
    (f : H →* G) (hf : DenseRange f) :
    (N.comap f).index = N.index := by
  have he (x y : H) :
      (x : H ⧸ N.comap f) = y ↔ (f x : G ⧸ N) = f y := by
    rw [QuotientGroup.eq, QuotientGroup.eq, mem_comap, map_mul, map_inv]
  let i : (H ⧸ N.comap f) → G ⧸ N :=
    Quotient.lift (fun x => (f x : G ⧸ N)) (fun x y h => (he _ _).mp (Quotient.sound h))
  rw [index_eq_card, index_eq_card]
  refine Nat.card_congr (Equiv.ofBijective i ⟨?_, ?_⟩)
  · intro x y h
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact (he _ _).mpr h
  · have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology_iff.mpr hN
    have hd : DenseRange (fun x => (f x : G ⧸ N)) :=
      QuotientGroup.mk_surjective.denseRange.comp hf QuotientGroup.continuous_mk
    intro x
    have hx := hd x
    rw [(isClosed_discrete _).closure_eq] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy⟩

end OAI.NumberTheory.Langlands.Subgroup
