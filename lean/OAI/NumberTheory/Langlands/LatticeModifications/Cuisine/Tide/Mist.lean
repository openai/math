module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Spray
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Splitting fresh sprays by face slots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Filter
open scoped Ac

variable {I : Type} {s : Station I} {S T : Finset ℕ}
variable {Y P : I → Tokens} {w : Qty}

private theorem restrict (h : Spray s w Y)
    (e : ∀ᶠ i in s.U.f, P i = (Y i).onSlots S) :
    ∃ u, Spray (s.onSlots S) u P := by
  have sub : ∀ᶠ i in s.U.f, P i ⊆ Y i :=
    e.mono fun _ e _ t => (Tokens.mem_onSlots.mp (e ▸ t)).1
  refine ⟨fun c => if c.1 ∈ S then w c else 0, ?_, h.spare.mono sub, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · exact (sub.and h.allowed.valid).mono fun i hi => hi.1.trans hi.2
    · change ∀ᶠ i in s.U.f, (P i).Fits (s.F.onSlots S)
      filter_upwards [h.allowed.fits,e] with i f eq
      rw [eq]
      constructor
      · rw [Face.slots_onSlots]
        intro t h
        obtain ⟨a,b⟩ := Tokens.mem_onSlots.mp h
        exact Finset.mem_inter.mpr ⟨f.1 _ a,b⟩
      · intro t h k l eq
        obtain ⟨a,b⟩ := Tokens.mem_onSlots.mp h
        exact Face.mem_onSlots.mpr ⟨f.2 _ a k l eq,b⟩
  · exact (e.and h.width).mono fun i hi => funext fun c => by
      rw [hi.1, Tokens.width_onSlots, hi.2]
  · intro c
    dsimp only
    split
    · exact h.nonneg _
    exact le_rfl
  · intro c n
    dsimp only
    split
    · exact h.supports c (fun a => n (Face.mem_onSlots.mpr ⟨a,‹_›⟩))
    rfl
  · exact (sub.and h.steps).mono fun _ hi t a => hi.2 t (hi.1 a)
  · exact (sub.and h.early).mono fun _ hi m w b => (hi.2 m w b).mono hi.1 le_rfl

/-- The disjoint partition can be literal even off the large set.
This is useful for constructing the corresponding ribs (also literal). -/
theorem Spray.partition (h : Spray s w Y)
    (sep : Disjoint S T) (cover : s.F.slots ⊆ S ∪ T) :
    ∃ P Q u v, Spray (s.onSlots S) u P ∧ Spray (s.onSlots T) v Q ∧
      ∀ i, Disjoint (P i) (Q i) ∧ P i ∪ Q i = Y i := by
  let P i := (Y i).onSlots S
  let Q i := Y i \ P i
  have cq : ∀ᶠ i in s.U.f, Q i = (Y i).onSlots T := by
    filter_upwards [h.allowed.fits] with i f
    apply Finset.ext
    intro t
    simp only [Q, P, Finset.mem_sdiff, Tokens.mem_onSlots]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a,(Finset.mem_union.mp (cover (f.1 _ a))).resolve_left (fun c => b ⟨a,c⟩)⟩
    · rintro ⟨a,b⟩
      exact ⟨a,fun c => Finset.disjoint_left.mp sep c.2 b⟩
  obtain ⟨_,p⟩ := restrict (P := P) (S := S) h (.of_forall fun _ => rfl)
  obtain ⟨_,q⟩ := restrict h cq
  exact ⟨P,Q,_,_,p,q,fun _ => ⟨Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp b).2 a,
    Finset.union_sdiff_of_subset (fun _ a => (Tokens.mem_onSlots.mp a).1)⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
