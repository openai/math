module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Peeler
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.SlotMult
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import Mathlib.Tactic.Linarith

/-! Products across disjoint slots have separate shards. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT Supply Cuisine Filter

variable {I : Type} {M : Machine I}
    {s : Station I} {p : Lamps M} {S T : Finset ℕ}
    {x y : Qty} {a b : Batch M.N}

namespace PIT

lemma Near.slotAdd (pad : s.pad = 0) {z w}
    (l : Near (s.onSlots S) z x) (r : Near (s.onSlots T) w y) :
    Near s (z+w) (x+y) where
  supports := (l.supports.mono (Face.onSlots_subset ..)).add
    (r.supports.mono (Face.onSlots_subset ..))
  current := (l.current.and r.current).mono fun _ h =>
    (h.1.mono (Face.onSlots_subset ..)).add (h.2.mono (Face.onSlots_subset ..))
  le := (l.le.and r.le).mono fun _ h => add_le_add h.1 h.2
  upper c ε he := ((l.upper c _ (half_pos he)).and (r.upper c _ (half_pos he))).mono fun i h =>
    (add_le_add h.1 h.2).trans (by
      change x c + s.pad + ε/2 + (y c + s.pad + ε/2) ≤ x c + y c + s.pad + ε
      linarith)

lemma Shoal.staysSlots (l : Shoal (s.onSlots S) x a) : a.Stays s.U S :=
  l.stays.mono (show (s.F.onSlots S).slots ⊆ S by
    rw [Face.slots_onSlots]
    exact Finset.inter_subset_right)

lemma Shoal.useSlots (l : Shoal (s.onSlots S) x a) :
    ∀ᶠ i in s.U.f, ∀ t ∈ a.use i, t.slot ∈ S := by
  apply l.allowed.fits.mono
  intro i h t ht
  have k : t.slot ∈ (s.F.onSlots S).slots :=
    h.slots (Finset.mem_image_of_mem _ ht)
  rw [Face.slots_onSlots] at k
  exact (Finset.mem_inter.mp k).2

lemma Shoal.wordSlots (l : Shoal (s.onSlots S) x a) :
    ∀ᶠ i in s.U.f, ∀ j,
    (word ((a i).term j)).onSlots S = word ((a i).term j) := by
  apply l.useSlots.mono
  intro i h j
  exact Finset.filter_true_of_mem (fun _ e => h _ (a.subset_use i j e))

lemma Shoal.slotFresh (l : Shoal (s.onSlots S) x a)
    (r : Shoal (s.onSlots T) y b) (d : Disjoint S T) : Fresh s.U a b :=
  (l.useSlots.and r.useSlots).mono fun _ h =>
    Finset.disjoint_left.mpr fun _ i j => Finset.disjoint_left.mp d (h.1 _ i) (h.2 _ j)

lemma Shoal.slotMul (l : Shoal (s.onSlots S) x a)
    (r : Shoal (s.onSlots T) y b) (d : Disjoint S T) (pad : s.pad = 0) :
    Shoal s (x+y) (a.mul b) where
  width := by
    obtain ⟨z, zl, hz⟩ := l.width
    obtain ⟨w, wr, hw⟩ := r.width
    change ∀ᶠ _ in s.U.f, _ at hz hw
    refine ⟨_, zl.slotAdd pad wr, ?_⟩
    have h := (show a.Clean s.U from l.cleanBox).cat r.cleanBox (l.slotFresh r d)
    filter_upwards [h, hz, hw] with i c hi ki ⟨j, k⟩
    dsimp only
    refine ⟨(c j k).1, ?_⟩
    rw [(c j k).2.2, Tokens.width_union (c j k).2.1, (hi j).2, (ki k).2]
    rfl
  allowed :=
    have l' : Allowed s.U s.K s.F a.use :=
      l.allowed.enlarge (.of_forall fun _ => le_rfl) (Face.onSlots_subset ..)
    have r' : Allowed s.U s.K s.F b.use :=
      r.allowed.enlarge (.of_forall fun _ => le_rfl) (Face.onSlots_subset ..)
    (l'.union r').mono (l.cleanBox.use_mul r.cleanBox)
  spare := (l.spare.union r.spare).mono (l.cleanBox.use_mul r.cleanBox)

lemma Swarm.mulShard (l : Swarm (s.onSlots S) x a)
    (r : Swarm (s.onSlots T) y b) (d : Disjoint S T) :
    Shard s S (a.mul b) ∧ Shard s T (a.mul b) := by
  have h := (show a.Clean s.U from l.cleanBox).cat r.cleanBox (l.slotFresh r.toShoal d)
  obtain ⟨_, hl⟩ := l.markers
  obtain ⟨_, hr⟩ := r.markers
  change ∀ᶠ _ in s.U.f, _ at hl hr
  constructor
  · filter_upwards [h, l.wordSlots, r.wordSlots, hl] with i h a b ⟨_, m, _⟩ ⟨j,k⟩
    rw [(h j k).2.2, Slots.union, a j, Slots.empty (b k) d.symm, Finset.union_empty]
    exact ⟨_, m j⟩
  · filter_upwards [h, l.wordSlots, r.wordSlots, hr] with i h a b ⟨_, m, _⟩ ⟨j,k⟩
    rw [(h j k).2.2, Slots.union, b k, Slots.empty (a j) d, Finset.empty_union]
    exact ⟨_, m k⟩

lemma Bisects.whiteAdd (b : Bisects s S T)
    (l : (s.F.onSlots S).White x) (r : (s.F.onSlots T).White y) :
    s.F.White (x+y) where
  supports := (l.supports.mono (Face.onSlots_subset ..)).add
    (r.supports.mono (Face.onSlots_subset ..))
  nonneg := add_nonneg l.nonneg r.nonneg
  positive z hz := by
    rcases Finset.mem_union.mp (b.cover hz) with g|g
    · obtain ⟨k, hk⟩ := l.positive z (by rw [Face.slots_onSlots]; exact Finset.mem_inter.mpr ⟨hz,g⟩)
      exact ⟨k, add_pos_of_pos_of_nonneg hk (r.nonneg _)⟩
    · obtain ⟨k, hk⟩ := r.positive z (by rw [Face.slots_onSlots]; exact Finset.mem_inter.mpr ⟨hz,g⟩)
      exact ⟨k, add_pos_of_nonneg_of_pos (l.nonneg _) hk⟩
end PIT

namespace Cuisine

lemma lenSlotMul (solo : M.SoloSlot s.U) (d : Disjoint S T)
    (l : a.Stays s.U S) (r : b.Stays s.U T) (p : Lamps M) :
    ∀ᶠ i in s.U.f,
      len _ (glow p (a.mul b) i) =
        len _ (glow p a i) * (M.bench i).rank (M.value b i) := by
  apply (solo.mult d l r).mono
  intro i e
  refine ((len _).isIso ((p i).eval.map_isIso e)).symm.trans ?_
  change len _ ((p i).eye.eval _) = len _ ((p i).eye.eval _) * _
  rw [Bench.Eye.len_eval, Bench.Eye.len_eval, Bench.rank_tensor, ← mul_assoc]

lemma Peeler.mul (k : Peeler s p S T) (g : Peeler s p T S)
    (l : Swarm (s.onSlots S) x a) (r : Swarm (s.onSlots T) y b) :
    Tandem s p S T (x+y) (a.mul b) := by
  obtain ⟨_, c⟩ := k.cal
  obtain ⟨_, d⟩ := g.cal
  have v := l.mulShard r k.sep
  refine ⟨l.slotMul r.toShoal k.sep c.pad, ?_, v.1, v.2, ?_⟩
  · exact Bisects.whiteAdd ⟨k.sep,k.cover⟩ l.white r.white
  obtain ⟨m, hm⟩ := c.hasRoom l
  obtain ⟨n, hn⟩ := d.rank_bound (d.hasRoom r)
  change ∀ᶠ _ in s.U.f, _ at hm hn
  refine ⟨m*n, ?_⟩
  filter_upwards [lenSlotMul k.solo k.sep l.staysSlots r.staysSlots p, hm, hn] with i e i1 i2
  exact e.trans_le (mul_le_mul i1 i2 (Bench.rank_nonneg ..) ((len _).nonneg _ |>.trans i1))

end Cuisine
end OAI.NumberTheory.Langlands.LatticeModifications
