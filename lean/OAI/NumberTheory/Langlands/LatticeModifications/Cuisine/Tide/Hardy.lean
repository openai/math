module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Spray
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots
public import OAI.NumberTheory.Langlands.LatticeModifications.Stays
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.NeutralCoords
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Mist
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.RibOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral.SlotNeutral
import OAI.NumberTheory.Langlands.LatticeModifications.Blur
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Hardiness passes to whiskering disjoint stays.

To test hardiness of a whiskering, split the extra payload in two.
Its S-part goes into testing hardiness on S. Its T-part may be
charged to the size of the spectator, since attaching it to the
spectator preserves the swarm condition.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {S T : Finset ℕ}

structure Oar (s : Station I) (p : Lamps M) (S T : Finset ℕ) : Prop where
  sep : Disjoint S T
  cover : s.F.slots ⊆ S ∪ T
  ne : (s.onSlots T).F.Nonempty
  solo : M.SoloSlot s.U
  good : ∀ i, (p i).Good
  bound {y} {c : Batch M.N} :
    Swarm (s.onSlots T) y c →
      ∃ k, ∀ᶠ i in s.U.f, (M.bench i).rank (M.value c i) ≤ k

variable {Y P Q : I → Tokens}
variable {a b c : Batch M.N}
variable {s : Station I} {p : Lamps M}
variable {y : Qty}

private theorem spectator (ne : s.F.Nonempty) (h : Swarm s y c) :
    ∃ B, RoleSpare s.U B ∧
      ∀ {v Q}, Spray s v Q → (∀ᶠ i in s.U.f, Disjoint (B i) (Q i)) →
      Swarm s (y+v) (c.mul (.text M Q)) := by
  obtain ⟨_,_,_,a⟩ := h.sailed
  obtain ⟨B,sp,k⟩ := (Haul.basin_fit a).early
  refine ⟨B,sp,?_⟩
  intro v Q g d
  have e : Haul.Early s Q :=
    g.early.mono fun _ h m _ w b => h m w (b ne)
  have plus : s.F.White (y+v) := by
    refine ⟨h.white.supports.add g.supports, add_nonneg h.white.nonneg g.nonneg, ?_⟩
    intro r w
    obtain ⟨z,h⟩ := h.white.positive r w
    exact ⟨z, add_pos_of_pos_of_nonneg h (g.nonneg _)⟩
  exact (a.wr (.text M (w := fun _ => v) g.allowed g.spare g.width)
    (by simpa [Batch.text] using k e d)
    (a.near.plus_approach (Approaches.const g.supports))).swarm plus

private def splitRib (c : Batch M.N) (E : Battery M)
    (h : ∀ i, Disjoint (P i) (Q i) ∧ P i ∪ Q i = Y i) :
    Rib (c.mul (.word Y E)) ((Batch.word P E).mul (c.mul (.text M Q))) := by
  let t : Rib (.word Y E) ((Batch.word P E).mul (.text M Q)) :=
    fun i => {
      reindex := ⟨fun _ => ((),()), fun _ => (), fun _ => rfl, fun _ => rfl⟩
      degree := fun _ => show deg (Y i) = deg (P i) + deg (Q i) by
        rw [← (h i).2, deg_union (h i).1]
      iso := fun _ => (tRUnit (E i)).symm }
  exact (t.wl c).trans <| (Rib.assoc _ _ _).symm.trans <|
    ((Rib.braid _ _).wr _).trans (Rib.assoc _ _ _)

private theorem stays_subset : (s.onSlots S).F.slots ⊆ S := by
  rw [Station.onSlots]
  change (s.F.onSlots S).slots ⊆ S
  rw [Face.slots_onSlots]
  exact Finset.inter_subset_right

lemma stays_onSlots (h : Swarm (s.onSlots S) y c) : c.Stays s.U S :=
  h.toShoal.stays.mono stays_subset

variable {f : Tape M a b}

theorem Hardy.wr (h : Hardy (s.onSlots S) p f) (o : Oar s p S T)
    (l : a.Stays s.U S) (r : b.Stays s.U S) (hy : Swarm (s.onSlots T) y c) :
    Hardy s p (f.wr c) := by
  obtain ⟨A,sp,h⟩ := h
  obtain ⟨B,t,k⟩ := spectator o.ne hy
  refine ⟨fun i => A i ∪ B i,sp.union t,?_⟩
  intro _ _ g d E e
  obtain ⟨P,Q,u,v,x,z,eq⟩ := g.partition o.sep o.cover
  have apart : ∀ᶠ i in s.U.f, Disjoint (A i) (P i) ∧ Disjoint (B i) (Q i) := by
    filter_upwards [d] with i d
    rw [← (eq i).2] at d
    exact ⟨d.mono Finset.subset_union_left Finset.subset_union_left,
      d.mono Finset.subset_union_right Finset.subset_union_right⟩
  have n : (f.wr (.word P E)).Neutral s p :=
    h x (apart.mono fun _ => And.left) E e
  have big := k z (apart.mono fun _ => And.right)
  have add := (Batch.stays_word x.allowed E).mono stays_subset
  rw [neutral_wr_twice, neutral_wr_rib s p f (splitRib c E eq), ← neutral_wr_twice]
  exact n.wr_disjoint o.good o.solo o.sep (l.mul add) (r.mul add)
    (big.toShoal.stays.mono stays_subset) (o.bound big)

theorem Hardy.wl (h : Hardy (s.onSlots S) p f) (o : Oar s p S T)
    (l : a.Stays s.U S) (r : b.Stays s.U S) (hy : Swarm (s.onSlots T) y c) :
    Hardy s p (f.wl c) := by
  obtain ⟨A,sp,h⟩ := h.wr o l r hy
  exact ⟨A,sp,fun g d E e => (neutral_wl_wr ..).mpr (h g d E e)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
