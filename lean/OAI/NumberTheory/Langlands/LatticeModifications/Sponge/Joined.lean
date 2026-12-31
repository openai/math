module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.TandemProduct
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.SlotSplit
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Paired markers give a joint ticket
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}
variable {p : Lamps M} {S T : Finset ℕ} {x y : Qty}
variable {X Y X' Y' : Batch M.N} {a b : ℝ}

section

variable {m : Marker} {k : Kit} {A B : Tokens}

private lemma one_side (l : k.Marked A (m.onSlots S)) (n : (m.onSlots S).word.Nonempty) :
    k.Before (A \ m.word) m.word := by
  obtain ⟨w, hw⟩ := n
  have sub : (m.onSlots S).word ⊆ m.word := by
    rw [Marker.word_onSlots]; exact Slots.subset ..
  intro a ha b hb
  obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp ha
  have d := l.before a (Finset.mem_sdiff.mpr ⟨h, fun h0 => h' (sub h0)⟩) w hw
  rw [Marker.score_of_mem k hb, ← Marker.score_of_mem k (sub hw)]
  exact d

private lemma glue_mark (e : (m.onSlots S).word ∪ (m.onSlots T).word = m.word)
    (nx : (m.onSlots S).word.Nonempty) (ny : (m.onSlots T).word.Nonempty)
    (l : k.Marked A (m.onSlots S)) (r : k.Marked B (m.onSlots T)) :
    k.Marked (A ∪ B) m where
  subset := by
    rw [← e]
    exact Finset.union_subset_union l.subset r.subset
  before := by
    intro a ha b hb
    obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_union.mp h with h|h
    · exact one_side l nx a (Finset.mem_sdiff.mpr ⟨h,h'⟩) b hb
    · exact one_side r ny a (Finset.mem_sdiff.mpr ⟨h,h'⟩) b hb

lemma split_marker (bis : Bisects s S T) (h : m.slots = s.F.slots) :
    (m.onSlots S).word ∪ (m.onSlots T).word = m.word := by
  rw [Marker.word_onSlots, Marker.word_onSlots]
  refine Slots.cover fun t ht => bis.cover ?_
  rw [← h, ← m.slots_word]
  exact Finset.mem_image_of_mem _ ht

lemma split_unit (bis : Bisects s S T) (h : m.slots = s.F.slots) (σ : Scale) :
    σ.unit m = σ.unit (m.onSlots S) * σ.unit (m.onSlots T) := by
  unfold Scale.unit
  rw [← split_marker bis h, Finset.prod_union]
  rw [Marker.word_onSlots, Marker.word_onSlots]
  exact Slots.disjoint _ bis.disjoint

lemma join_marker (bis : Bisects s S T) (h : m.slots = s.F.slots)
    (l : (m.onSlots S).For (s.F.onSlots S)) (r : (m.onSlots T).For (s.F.onSlots T)) :
    m.For s.F := by
  refine ⟨h, l.2.1, ?_⟩
  rw [← split_marker bis h]
  exact (l.2.2.enlarge (Face.onSlots_subset ..)).union (r.2.2.enlarge (Face.onSlots_subset ..))

end


variable {m : I → Marker} {u v : I → Qty}

theorem join_swell (bis : Bisects s S T) (pad : s.pad = 0)
    (nx : (s.F.onSlots S).Nonempty) (ny : (s.F.onSlots T).Nonempty)
    (h : ∀ᶠ i in s.U.f, (m i).slots = s.F.slots)
    (l : Swell M (s.onSlots S) x X u (Slots.markers m S) a)
    (r : Swell M (s.onSlots T) y Y v (Slots.markers m T) b) :
    Swell M s (x+y) (X.mul Y) (u+v) m (a*b) := by
  have ll := (l.swarm pad.ge).toShoal
  have rr := (r.swarm pad.ge).toShoal
  have lx : X.Clean s.U := ll.cleanBox
  have ly : Y.Clean s.U := rr.cleanBox
  have cat := lx.cat ly (ll.slotFresh rr bis.disjoint)
  have mass : Tendsto (fun i => weight M (X.mul Y) i * s.unit m i) s.U.f (𝓝 (a*b)) := by
    have q : Tendsto _ s.U.f (𝓝 a) := l.mass
    refine (q.mul r.mass).congr' ?_
    filter_upwards [h] with i hi
    unfold Station.unit
    rw [weight_mul, split_unit bis hi]
    exact mul_mul_mul_comm ..
  refine ⟨⟨⟨?_, (ll.slotMul rr bis.disjoint pad).allowed, ?_⟩, ?_, ?_, ?_⟩,
    bis.whiteAdd l.white r.white, mass⟩
  · exact (l.marked.approaches.enlarge (Face.onSlots_subset ..)).add
      (r.marked.approaches.enlarge (Face.onSlots_subset ..))
  · have hl := l.marked.term
    have hr := r.marked.term
    change ∀ᶠ _ in s.U.f, _ at hl hr
    filter_upwards [cat, hl, hr] with i c hi ki ⟨j,k⟩
    dsimp only at *
    refine ⟨(c j k).1, ?_⟩
    rw [(c j k).2.2, Tokens.width_union (c j k).2.1, (hi j).2, (ki k).2]
    rfl
  · have o : s.Open X.use := ⟨l.marked.regular.spare, l.marked.regular.regular⟩
    have p : s.Open Y.use := ⟨r.marked.regular.spare, r.marked.regular.regular⟩
    exact (o.union p).mono (lx.use_mul ly)
  · have hl := l.marked.badge
    have hr := r.marked.badge
    unfold PIT.Badge at hl hr ⊢
    change ∀ᶠ _ in s.U.f, _ at hl hr
    filter_upwards [cat, hl, hr, h] with i c L R hi
    refine ⟨?_, join_marker bis hi L.2.1 R.2.1, fun _ => L.2.2 nx⟩
    rintro ⟨j,k⟩
    rw [(c j k).2.2]
    exact glue_mark (split_marker bis hi) (L.2.1.nonempty nx) (R.2.1.nonempty ny) (L.1 j) (R.1 k)
  · exact ⟨_, mass.eventually (ge_mem_nhds (lt_add_one _))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
