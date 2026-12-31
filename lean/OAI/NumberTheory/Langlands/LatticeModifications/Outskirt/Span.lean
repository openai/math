module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tar
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-! For deck with a common shape on the given slots,
all subwords are supported on the same possibly wider face
and the same deck covers that face. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt

open Supply Filter

variable {I : Type} {U : UFrame I} {d : Deck U} {R : Roster I} {f H : Face}

/-- A shape on the relevant slots common to all supply lanes.
For example, any singleton deck. -/
def Spans (d : Deck U) (f H : Face) :=
  ∀ a ∈ d, a.shape.onSlots f.slots = H

namespace Spans

lemma singleton (a : Card U) (f : Face) :
    Spans {a} f (a.shape.onSlots f.slots) := by
  intro b hb
  rw [Finset.mem_singleton.mp hb]

lemma covers (h : Spans d f H) : d.Covers H := by
  intro a ha
  rw [← h a ha]
  exact Face.onSlots_subset ..

lemma geometry (h : Spans d f H) (c : d.Covers f) (n : d.Nonempty) :
    f ⊆ H ∧ f.slots = H.slots := by
  obtain ⟨a, ha⟩ := n
  rw [← h a ha, Face.slots_onSlots]
  exact ⟨fun i hi => Face.mem_onSlots.mpr ⟨c _ ha hi, Finset.mem_image_of_mem _ hi⟩,
    (Finset.inter_eq_right.mpr (Face.slots_mono (c a ha))).symm⟩


theorem support (h : Spans d f H) (r : R.Decks d f) :
    ∀ᶠ i in U.f, ∀ A : Tokens, A ⊆ (R.kit i).tokens → A.Fits f → H.supports A.width := by
  filter_upwards [r.heading.2, r.lane] with i head e A subset fit
  rw [e] at head
  rw [← h _ (r.valid.last_mem r.nonempty)]
  exact head.supports subset fit

end Spans

lemma wider_live (sub : f ⊆ H) (slots : f.slots = H.slots)
    {a x b} (l : XP.Live f a x b) : XP.Live H a x b where
  white := {
    supports := l.white.supports.mono sub
    nonneg := l.white.nonneg
    positive := fun r hr => l.white.positive r (slots.symm ▸ hr)
  }
  nonneg := l.nonneg
  le := by
    have : XP.cap f a x = XP.cap H a x := by
      unfold XP.cap
      rw [Finset.sum_subset sub fun c _ hc => l.white.supports c hc]
    exact this ▸ l.le

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
