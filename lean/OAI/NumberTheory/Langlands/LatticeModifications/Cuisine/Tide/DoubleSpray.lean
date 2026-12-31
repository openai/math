module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Spray
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterOffice
public import OAI.NumberTheory.Langlands.LatticeModifications.PktPerm
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Spindle
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook
import OAI.NumberTheory.Langlands.LatticeModifications.NeutralReorder
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral.SlotNeutral
import OAI.NumberTheory.Langlands.LatticeModifications.TandemProduct

/-!
# Resilient horizontal transport

Hardy edges are stable under whiskering with a spectator swarm.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

/-!
## Spraying a swarm
-/

section
open Supply PIT Filter
open scoped Ac

variable {I : Type} {s : Station I} {M : Machine I}
variable {w : Qty} {Y : I → Tokens}

theorem Spray.swarm (hne : s.F.Nonempty) {x : Qty} {a : Batch M.N}
    (h : Spray s w Y) (l : Swarm s x a)
    (disj : ∀ᶠ i in s.U.f, Disjoint (a.use i) (Y i))
    {E} (e : RankOne M s.U E) :
    Swarm s (x+w) (a.mul (.word Y E)) := by
  obtain ⟨_,_,_,hh⟩ := l.sailed
  refine (hh.wr (Sponge.spray_freight h e) ?_
    (hh.near.plus_approach (Approaches.const h.supports))).swarm ?_
  · rw [Batch.use_word]
    filter_upwards [disj,hh.term,h.early,l.allowed.valid] with i d t g u
    exact ⟨d,fun j => g _ ((t j).2.2.1.subset.trans ((a.subset_use i j).trans u))
      ((t j).2.2.2.2 hne)⟩
  · refine ⟨l.white.supports.add h.supports, fun i => add_nonneg (l.white.nonneg i) (h.nonneg i), fun r q => ?_⟩
    obtain ⟨z,v⟩ := l.white.positive r q
    exact ⟨z, add_pos_of_pos_of_nonneg v (h.nonneg _)⟩

end

/-!
## Spray bisects into sprays
-/

section
open Supply PIT Filter
open scoped Ac

variable {I : Type} {s : Station I} {M : Machine I}
variable {w : Qty} {Y : I → Tokens}

lemma Spray.slots (h : Spray s w Y) (S : Finset ℕ) :
    Spray (s.onSlots S) (PIT.Qty.onSlots w S) (Slots.words Y S) where
  allowed := ⟨(h.allowed.mono (B := Slots.words Y S) (.of_forall fun i => Slots.subset _ _)).valid,
    h.allowed.fits.mono fun i hi => Slots.fits hi S⟩
  spare := h.spare.mono (.of_forall fun i => Slots.subset _ _)
  width := h.width.mono fun i hi => (Slots.width _ S).trans (by rw [hi])
  nonneg c := by
    unfold PIT.Qty.onSlots
    split
    · exact h.nonneg c
    · exact le_rfl
  supports := Slots.supports h.supports S
  steps := h.steps.mono fun _ hi t ht => hi t (Slots.subset _ _ ht)
  early := h.early.mono fun _ hi m e g a ha => hi m e g a (Slots.subset _ _ ha)

lemma Spray.packet {S T} (h : Spray s w Y) (bis : Bisects s S T)
    (E : ∀ i, M.N i) :
    ∀ᶠ i in s.U.f, Nonempty (PktPerm (Batch.word Y E i)
      ((Batch.word (Slots.words Y S) E i).mul (Batch.text M (Slots.words Y T) i))) := by
  filter_upwards [h.allowed.fits] with i hi
  exact ⟨{
    reindex := ⟨fun x => (x,x),fun x => x.1,fun _ => rfl, fun _ => rfl⟩
    degree := fun _ => (congrArg deg (bis.union hi).symm).trans
      (deg_union (Slots.disjoint _ bis.disjoint))
    iso := fun _ => (tRUnit _).symm
  }⟩

end

/-!
## Hardy whiskering with disjoint slots

Factor the new spray into two payloads, assigning the battery to
the piece on the moving side. Move this payload next to f. Then
Hardy handles this half of the spray. The remaining payload rides
on top of a spectator swarm, which is light enough not to interfere.
-/

section
open Supply PIT Filter
open scoped Ac

variable {I : Type} {s : Station I} {M : Machine I}
section
open Sponge

variable {p : Lamps M} {S T : Finset ℕ} {x y : Qty}
variable {a a' b : Batch M.N} {f : Tape M a a'}

theorem Hardy.coil
    (bis : Bisects s S T) (ns : (s.F.onSlots S).Nonempty) (nt : (s.F.onSlots T).Nonempty)
    (h : Fabric s p S T) (g : ∀ i, (p i).Good)
    (l : Swarm (s.onSlots S) x a) (r : Swarm (s.onSlots S) x a')
    (k : Swarm (s.onSlots T) y b) (hf : Hardy (s.onSlots S) p f) :
    Hardy s p (f.wr b) := by
  obtain ⟨A,sa,push⟩ := hf
  refine ⟨_, ((sa.union l.spare).union r.spare).union k.spare, ?_⟩
  intro w Y sy d E e
  simp only [Finset.disjoint_union_left] at d
  have dj {U : I → Tokens} (R) (dU : ∀ᶠ i in s.U.f, Disjoint (U i) (Y i)) :
      ∀ᶠ i in s.U.f, Disjoint (U i) (Slots.words Y R i) :=
    dU.mono fun _ di => di.mono_right (Slots.subset _ _)
  have sa := (sy.slots S).swarm ns l (dj S (d.mono fun _ z => z.1.1.2)) e
  have sa' := (sy.slots S).swarm ns r (dj S (d.mono fun _ z => z.1.2)) e
  have ue : RankOne M s.U (fun _ => tUnit _) := .of_forall fun i => by simp
  have sb := (sy.slots T).swarm nt k (dj T (d.mono fun _ z => z.2)) ue
  have ok := (push (sy.slots S) (dj S (d.mono fun _ z => z.1.1.1)) E e).wr_disjoint
    g h.left.solo bis.disjoint sa.toShoal.staysSlots sa'.toShoal.staysSlots
    sb.toShoal.staysSlots (h.flip.rbound sb)
  rw [Tape.neutral_assoc _ _ g] at ok ⊢
  refine (Tape.neutral_wr_perm s p g f ?_).mpr ok
  filter_upwards [sy.packet bis E] with i ⟨d⟩
  exact ⟨((d.wl _).trans (PktPerm.assoc ..).symm).trans
    (((PktPerm.braid ..).wr _).trans (.assoc ..))⟩

theorem hardy_wl (g : ∀ i, (p i).Good) (hf : Hardy s p (f.wr b)) :
    Hardy s p (f.wl b) := by
  obtain ⟨_,sa,push⟩ := hf
  exact ⟨_,sa,fun spray d E e => (Tape.neutral_roll _ _ g ..).mpr (push spray d E e)⟩

end

open Sponge Emission Stereo
variable {K : Ac.{0}} [Tensor K] {L : Theme I} {e : Years K L}
variable {U : UFrame I} {p : e.Buttons} {d : ℕ → ℕ} {t : Twin} {m : L.Records}
variable {S T : Finset ℕ}
local notation "joint" => m.station U t.face

theorem hardy_together
    (h : Ready U p d t m) (o : Orientation t S T)
    {x y : Qty} {a a' b : Batch (e.machine m).N} {f : Tape (e.machine m) a a'}
    (l : Swarm ((joint).onSlots S) x a) (r : Swarm ((joint).onSlots S) x a')
    (k : Swarm ((joint).onSlots T) y b) (hf : Hardy ((joint).onSlots S) (e.lamp m) f) :
    Hardy (joint) (e.lamp m) (f.wr b) ∧ Hardy (joint) (e.lamp m) (f.wl b) := by
  have g := fun i => (lamps_balanced h i).toGood
  have v := hf.coil (o.bisects h.good rfl) (o.nonempty h) (o.flip.nonempty h)
    (o.fabric h) g l r k
  exact ⟨v, hardy_wl g v⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
