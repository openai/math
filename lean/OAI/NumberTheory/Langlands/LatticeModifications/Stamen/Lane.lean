module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.Graft.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Kiln
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Restarts
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Node

/-!
# Synchronizing stamps by lane word

At the kitchen, the stamps obtained from the station of a
single slot agree with those obtained by cutting the full
station's stamps, *as words*. That is sufficient to pass
Swells for use in Kiln.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open Cuisine PIT Supply Sponge Iris Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {x : Qty}
  {X : Batch M.N} {u : I → Qty} {a : ℝ} {m n : I → Marker}

private lemma swap (w : Swell M s x X u m a) (k : Final s n)
    (e : ∀ i, (n i).word = (m i).word) : Swell M s x X u n a := by
  have ueq : s.unit n = s.unit m := by
    funext i
    simp [Station.unit,Scale.unit,e i]
  refine ⟨⟨w.marked.toClear,w.marked.regular,?_,?_⟩,w.white,by rw [ueq]; exact w.mass⟩
  · exact ((w.marked.badge.and k.valid).and k.gate).mono fun i p =>
      ⟨fun j => ⟨by rw [e]; exact (p.1.1.1 j).subset, by rw [e]; exact (p.1.1.1 j).before⟩,
        p.1.2.1,p.2⟩
  · rw [ueq]; exact w.marked.mass

variable {T : Theme I} {U : UFrame I} {r : T.Records}
    {F G H : Face} {S : Finset ℕ}

lemma lane (g : F.Graft G H) (slots : F.slots = S)
    (k : Final (r.station U H) (r.mark H))
    (w : Swell M (r.station U F) x X u (r.mark F) a) :
    Swell M ((r.station U H).onSlots S) x X u (Slots.markers (r.mark H) S) a := by
  subst S
  have z : Restarts ((r.station U H).onSlots F.slots) (r.station U F) := by
    have z : Restarts ((r.station U H).onSlots F.slots) (r.station U (H.onSlots F.slots)) := rfl
    rwa [g.onSlots] at z
  refine swap (z.symm.swell w) (k.onSlots _) ?_
  intro i
  let l := r.roster.lane i
  change (H.slots ∩ F.slots).image (l.last H).token = F.slots.image (l.last F).token
  rw [Finset.inter_eq_right.mpr g.subslots]
  exact Finset.image_congr fun j hj => by
    simp [Marker.token,Lane.last,Lane.marker,g.name hj]

lemma labeled (w : Swell M s x X u m a) {A} (l : Labels M A X)
    (p : ∀ᶠ i in s.U.f, (A i).Plain) : Coal M s m x a X := by
  have e : X.use = A := by
    funext i
    have univ : Finset.univ = ({(l i).j} : Finset _) := by
      ext j; simp [(l i).only j]
    rw [Batch.use,univ,Finset.singleton_biUnion]
    exact (l i).word_eq
  refine ⟨⟨_, ⟨⟨w.white,?_,?_,?_,w.marked.badge.mono (fun _ => And.right ∘ And.right),?_⟩,p⟩, ⟨l⟩⟩,_,w⟩
  · refine w.marked.approaches.congr (w.marked.term.mono ?_)
    intro i h
    change u i = (A i).width
    rw [← (l i).word_eq]
    exact (h _).2.symm
  · rw [← e]
    exact w.marked.allowed
  · exact w.marked.badge.mono fun i h => ⟨(l i).word_eq ▸ h.1 (l i).j, h.2.1⟩
  · rw [← e]
    exact w.marked.regular.spare

lemma stamp {d : Deck U} (h : r.decks d F) :
    Final (r.station U F) (r.mark F) :=
  ⟨h.finalMarker, (h.growing.eventually (eventually_ge_atTop 5)).mono fun _ g _ => g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
