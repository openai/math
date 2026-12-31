module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
public import OAI.NumberTheory.Langlands.LatticeModifications.Blur
import OAI.NumberTheory.Langlands.LatticeModifications.Unblur
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Peeling mixed packets

A mixed-width tandem becomes a swarm after blurring on one side. Moreover:
the unblur tape induces an iso on annual evaluations. And any inbound
tape from that side lifts.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT Filter

variable {I : Type} {M : Machine I}

/-- Conditions for running on the left side `S`. Use `Tandem.symm` to switch sides. -/
structure Peeler (s : Station I) (p : Lamps M) (S T : Finset ℕ) : Prop where
  solo : M.SoloSlot s.U
  sep : Disjoint S T
  cover : s.F.slots ⊆ S ∪ T
  cal : ∃ v, Calories (s.onSlots S) p v

variable {s : Station I} {p : Lamps M} {S T : Finset ℕ} {a b : Batch M.N} {x y : Qty}

lemma Shard.blur (h : Shard s S a) (k : a.Clean s.U) :
    ∃ m : Stamping (M.blur S a), m.Valid (s.onSlots S) := by
  unfold Shard at h
  choose! w hw using fun i (j : (a i).idx)
    (hi : ∃ m, (s.K i).Marked ((word ((a i).term j)).onSlots S) m ∧
      m.slots = (s.F.onSlots S).slots ∧ (s.onSlots S).Gate m) => hi
  refine ⟨w, ?_⟩
  change ∀ᶠ i in s.U.f, _
  filter_upwards [h, k] with i hi ki j
  simp only [Machine.blur, Pkt.blur, Atom.blur_word _ _ _ (ki j)]
  exact hw i j (hi j)

namespace Peeler

variable (k : Peeler s p S T)
include k

lemma stay (h : Tandem s p S T x a) : a.Stays s.U (S ∪ T) :=
  h.toShoal.stays.mono k.cover

lemma iso (h : Tandem s p S T x a) : ∀ᶠ i in s.U.f, ((M.unblur S a).map p i).IsIso :=
  k.solo.map_unblur k.sep (k.stay h) p

lemma swarm (h : Tandem s p S T x a) :
    Swarm (s.onSlots S) (x.onSlots S) (M.blur S a) := by
  obtain ⟨v, c⟩ := k.cal
  obtain ⟨m, hm⟩ := h.left.blur h.toShoal.cleanBox
  refine (c.of_hasRoom (h.toShoal.blur S c.pad.ge) (Slots.white h.white S) hm ?_).swarm
  obtain ⟨u, hu⟩ := h.holds
  exact ⟨u, ((k.iso h).and hu).mono fun _ z => ((len _).isIso z.1).trans_le z.2⟩

lemma lift (h : Tandem s p S T x a) (n : Shoal (s.onSlots S) y b) (f : Tape M b a) :
    ∃ g : Tape M b (M.blur S a), ∀ᶠ i in s.U.f, (g i).seq (M.unblur S a i) = f i := by
  refine k.solo.factor_unblur k.sep (k.stay h) (n.stays.mono ?_) f
  change (s.F.onSlots S).slots ⊆ S
  rw [Face.slots_onSlots]
  exact Finset.inter_subset_right

end Peeler
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
