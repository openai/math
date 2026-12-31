module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterRise
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-! # Launch vertex parcels -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Launch

open Cube Supply

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {e : Edict M D ι} {r : Roles I} {b : Region M}

theorem use_subset_all (l : Launch M D) (v : Vtx l.n) (i) :
    (l.obj v).box.use i ⊆ l.all i :=
  Batch.use_subset _ _ fun _ _ h =>
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, h⟩

variable {l : Launch M D}

theorem OK.parcel (h : l.OK e r b) (v : Vtx l.n) :
    Parcel M e.st r (l.obj v) where
  approaches := by
    suffices ∀ n : ℕ, Approaches e.st.U e.st.F (n • l.fee.year) (n • l.fee.width) from this _
    intro n
    induction n with
    | zero => simpa only [zero_smul] using! Approaches.const (U := e.st.U) e.st.F.supports_zero
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      exact ih.add h.width
  allowed := h.usage.toAllowed.mono (.of_forall (l.use_subset_all v))
  term := h.sound.mono (fun _ hi _ => hi.2 v)
  usage := h.usage.mono (.of_forall (l.use_subset_all v))
  bound := ⟨1, h.sound.mono fun i hi => by
    simp [weight, obj, Pkt.single, Hop.atV, hi.1.rank]
    change Fintype.card Unit ≤ 1; simp⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Launch
