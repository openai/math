module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.DuoPass
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Lane
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
Sibling stamp calibration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall Filter
open scoped Ac

lemma marker_parts (m : Marker) {l r : Finset ℕ}
    (d : Disjoint l r) (h : m.slots ⊆ l ∪ r) :
    m.word = (m.onSlots l).word ∪ (m.onSlots r).word ∧
      Disjoint (m.onSlots l).word (m.onSlots r).word := by
  rw [Marker.word_onSlots,Marker.word_onSlots]
  refine ⟨?_,Finset.disjoint_left.mpr fun _ a b => Finset.disjoint_left.mp d
    (Tokens.mem_onSlots.mp a).2 (Tokens.mem_onSlots.mp b).2⟩
  ext t
  rw [Finset.mem_union, Tokens.mem_onSlots, Tokens.mem_onSlots, ← and_or_left]
  refine iff_self_and.mpr fun ht => Finset.mem_union.mp (h ?_)
  obtain ⟨_,i,rfl⟩ := Marker.mem_word.mp ht
  exact i

variable {r : Roster} {S : Shape r}
    {I : Type} {B : Machine I} {x y : Pod S B}
    {v : Arena S B} {w : Kiosk B}

namespace Kiosk

def markBoth (w : Kiosk B) (m : I → Marker) : Stamp B where
  mark := m
  aux i := w.left.aux i ⊗ₒ w.right.aux i

structure BothMarks (w : Kiosk B) (x y : Pod S B) (v : Arena S B)
    (m : I → Marker) : Prop where
  left (i) : (w.left.mark i).word = ((m i).onSlots x.F.slots).word
  right (i) : (w.right.mark i).word = ((m i).onSlots y.F.slots).word
  covers (i) : (m i).slots ⊆ x.F.slots ∪ y.F.slots
  final : FinalMarker v.wharf.st.U v.wharf.st.K v.wharf.st.F m
  gate : ∀ᶠ i in v.wharf.st.U.f, v.wharf.st.Gate (m i)

variable {p : Duo x y v} {m : I → Marker} (a : w.Ready p)

include a in
theorem Ready.sibling
    (l : x.wharf.st.s = v.wharf.st.s) (r : y.wharf.st.s = v.wharf.st.s)
    (h : w.BothMarks x y v m) :
    w.Sibling (v := v) (w.markBoth m) := by
  have e (i) : (m i).word = w.left.text i ∪ w.right.text i ∧
      Disjoint (w.left.text i) (w.right.text i) := by
    unfold Stamp.text
    rw [h.left, h.right]
    exact marker_parts _ a.slots (h.covers i)
  refine ⟨⟨?_,?_⟩,fun i => (congrArg deg (e i).1).trans (deg_union (e i).2),fun _ => rfl⟩
  · refine ⟨⟨h.final.valid.mono (fun _ s => s.2), h.final.valid.mono fun _ s => s.1.2.2⟩,
      (h.final.valid.and h.gate).mono (fun _ s => ⟨s.1.1,s.2⟩),
      h.final.roleSpare, ?_⟩
    have t := a.left.1.factor
    have n := a.right.1.factor
    rw [← a.fits.left.uf] at t
    rw [← a.fits.right.uf] at n
    have j := t.mul n
    rw [one_mul] at j
    refine j.congr' (Eventually.of_forall fun i => ?_)
    dsimp only [markBoth]
    unfold Station.unit Scale.unit
    rw [l,r,(e i).1,Finset.prod_union (e i).2,Bench.rank_tensor]
    exact mul_mul_mul_comm ..
  · intro A b s
    exact h.final.later A s b.valid

end Kiosk
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
