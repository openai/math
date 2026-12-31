module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-!
# Pinned markers

Stock subroutine common to swap (invite) and paid cubes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Supply Filter

variable {I : Type} {s : Station I} {m : I → Marker}

/-- Marker reserved in this station (not necessarily high). -/
structure Pinned (s : Station I) (m : I → Marker) : Prop where
  slot : ∀ᶠ i in s.U.f, (m i).slots = s.F.slots
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)
  allowed : Allowed s.U s.K s.F (fun i => (m i).word)
  spare : RoleSpare s.U (fun i => (m i).word)

namespace Pinned

variable {A : I → Tokens} {x : Qty}

lemma ord (h : OrdMark s x A m) (z : RoleSpare s.U A) : Pinned s m where
  slot := h.marked.mono fun _ => And.right
  gate := h.gate
  allowed := h.allowed.mono (h.marked.mono fun _ h => h.1.subset)
  spare := z.mono (h.marked.mono fun _ h => h.1.subset)

/-- Against a refilling stock, at a given white width, a pinned
marker can pay the whole width in plain tokens. -/
lemma fixed (p : Pinned s m) (hx : s.F.White x) (pad : 0 ≤ s.pad)
    (trim : ∀ W, RoleSpare s.U W → s.trim W)
    (refill : ∀ W, RoleSpare s.U W →
      ∃ Y, RoleSpare s.U Y ∧ Steps s x Y ∧
        ∀ᶠ i in s.U.f, Disjoint (W i) (Y i) ∧
          ∀ n : Marker, n.slots = s.F.slots → n.word ⊆ (s.K i).tokens → s.Gate n →
            (s.K i).Before (Y i) n.word) :
    ∃ A, RoleSpare s.U A ∧ OrdMark s x A m ∧
      ∀ᶠ i in s.U.f, (A i).width = x := by
  obtain ⟨Y,y,r,h⟩ := refill _ p.spare
  let A := fun i => Y i ∪ (m i).word
  have w : ∀ᶠ i in s.U.f, (A i).width = x := by
    filter_upwards [r.width,h] with i hr hh
    rw [Tokens.width_union hh.1.symm,hr,Marker.width,add_zero]
  have spare : RoleSpare s.U A := y.union p.spare
  refine ⟨A,spare,⟨⟨hx,?_,r.allowed.union p.allowed,?_,p.gate,trim _ spare⟩,?_⟩,w⟩
  · refine ⟨hx.supports,w.mono (fun _ h => h.symm ▸ hx.supports),w.mono (fun _ h => h.ge),?_⟩
    intro c ε he
    filter_upwards [w] with i hi
    rw [hi]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right pad) he.le
  · filter_upwards [p.slot,p.gate,p.allowed.valid,h] with i hs hg hv hi
    exact ⟨(hi.2 _ hs hv hg).marked,hs⟩
  · exact r.terms.mono fun i h => h.1.union (m i).plain

end Pinned
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
