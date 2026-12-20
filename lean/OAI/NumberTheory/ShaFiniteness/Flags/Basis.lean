module

public import OAI.NumberTheory.ShaFiniteness.Flags.Sub

/-!
# Bounded sublattices of rank lattices

Taking metric closure produces a complete sublattice.
-/

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set

variable {L : Type*} [RankLat L]

/-- Sublattice including top and bottom, to be used as a dense set of cuts. -/
structure IsBasisLattice (D : Set L) : Prop extends IsSublattice D where
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D

theorem isBasisLattice_univ : IsBasisLattice (univ : Set L) :=
  ⟨isSublattice_univ, trivial, trivial⟩

theorem _root_.CompleteSublattice.isBasisLattice (S : CompleteSublattice L) :
    IsBasisLattice (S : Set L) :=
  ⟨S.toSublattice.isSublattice, S.bot_mem, S.top_mem⟩

namespace IsBasisLattice

variable {D E : Set L} (h : IsBasisLattice D)
include h

theorem inter (k : IsBasisLattice E) : IsBasisLattice (D ∩ E) :=
  ⟨h.1.inter k.1, ⟨h.bot_mem, k.bot_mem⟩, ⟨h.top_mem, k.top_mem⟩⟩

theorem sup_mem ⦃a b : L⦄ (ha : a ∈ D) (hb : b ∈ D) : a ⊔ b ∈ D :=
  h.supClosed ha hb

theorem inf_mem ⦃a b : L⦄ (ha : a ∈ D) (hb : b ∈ D) : a ⊓ b ∈ D :=
  h.infClosed ha hb

theorem ofClosure : IsBasisLattice (closure D) where
  supClosed _ ha _ hb := map_mem_closure₂ continuous_sup ha hb (fun _ a _ b => h.sup_mem a b)
  infClosed _ ha _ hb := map_mem_closure₂ continuous_inf ha hb (fun _ a _ b => h.inf_mem a b)
  bot_mem := subset_closure h.bot_mem
  top_mem := subset_closure h.top_mem

/-- Metric closure as a complete sublattice. -/
def complete (h : IsBasisLattice D) : CompleteSublattice L :=
  .ofClosed (closure D) h.ofClosure.bot_mem h.ofClosure.top_mem
    h.ofClosure.sup_mem h.ofClosure.inf_mem isClosed_closure

theorem mem_complete {x : L} : x ∈ h.complete ↔ x ∈ closure D := Iff.rfl

theorem subset_complete : D ⊆ h.complete := subset_closure

theorem restrict (S : CompleteSublattice L) : IsBasisLattice {x : S | (x : L) ∈ D} where
  supClosed _ ha _ hb := h.sup_mem ha hb
  infClosed _ ha _ hb := h.inf_mem ha hb
  bot_mem := h.bot_mem
  top_mem := h.top_mem

theorem dense : Dense {x : h.complete | (x : L) ∈ D} :=
  Subtype.dense_iff.mpr <| closure_mono (fun x hx => ⟨⟨x, h.subset_complete hx⟩, hx, rfl⟩)

end IsBasisLattice
end OAI.NumberTheory.ShaFiniteness
