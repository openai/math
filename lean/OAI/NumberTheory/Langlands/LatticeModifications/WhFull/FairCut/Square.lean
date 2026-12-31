module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Claim
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reeving
import OAI.NumberTheory.Langlands.LatticeModifications.TesterPort
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Expansion and centering at a single year

Like the corridor in PIT `../../PIT/Pier`: expand by the same word,
then compare at a common center via split monos/epis.

Here also lift an arbitrary tape to the expanded pair: entry by
entry, carry payload unchanged. To commute with multiplication
by a mint with independent storage, use interchange for raw
matrices on the individual entries. We phrase this commutation on
`fire`, i.e., upon acting on the sections.

Public API below: packets `boost` and `center`, matrices in
`square`, `from_center`, `back`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

open PIT FullTest Supply Filter Impeller

open scoped Ac

variable {I : Type} {M : Machine I} {i : I}

@[expose] public section

variable (a : Pkt (M.N i) Grade)

@[implicit_reducible]
def retint (A : a.idx → Tokens) : Pkt (M.N i) Grade :=
  ⟨a.idx, fun j => ⟨deg (A j), (a.term j).aux⟩⟩

abbrev boost (D : Tokens) := retint a (fun j => word (a.term j) ∪ D)

abbrev center (C : Tokens) := retint a (fun _ => C)

theorem retint_word (A : a.idx → Tokens) (j) :
    word ((retint a A).term j) = A j := word_of rfl

abbrev MatAt (a b : Pkt (M.N i) Grade) :=
  Mat (M.R i) (M.bench i).A a b

end

open Posture

variable {D : Tokens} (v : EntryCoin M i D)

-- A pin denotes multiplication at whichever grade it visits.
def pin : Ent (M.R i) (M.bench i).A (stub _ 0) (stub _ (deg D)) :=
  Posture.write _ _ (refl _) (refl _) (Payload.carry (M.bench i).A v _) (zero_add _)

variable {r s : (M.bench i).S.Region}

theorem support_regrade {g h X Y} (c : Car (M.R i) (M.bench i).A g X Y)
    (e : g = h) (hc : (M.bench i).s.Supports r c.arr) :
    (M.bench i).s.Supports r (c.regrade e).arr := by
  subst h; exact hc

theorem support_pin (h : (M.bench i).s.Supports r v) :
    (M.bench i).s.Supports r (pin v).arr := by
  apply support_regrade
  erw [writeCar, Car.mk, Car.arr]
  exact ((M.bench i).s.supports_passive ..).seq
    ((((M.bench i).s.supports_passive ..).seq (h.wr _)).seq ((M.bench i).s.supports_passive ..))

section
variable {x y : Atom (M.N i) Grade} {g g' h h' : Grade}

abbrev roll (X : M.N i) (u : g + deg D = g') :=
  Payload.act (M.bench i).A (Payload.carry (M.bench i).A v X) ((M.R i).mul u)

theorem pin_reads (e : x.g = g) (u : g + deg D = g') :
    (trail ((add_zero _).trans e)).read (trail (by rw [e, u])) ((pin v).wl x) =
      roll v x.aux u := by
  have w : (Posture.refl (stub _ 0)).Writes (refl (stub _ (deg D)))
    (Payload.carry (M.bench i).A v _) (pin v) := ⟨_, rfl⟩
  have z : x.g + deg D = g' := by rw [e, u]
  have wo := (w.wl (refl x) ((add_zero _).trans e) z).via (tRUnit _).symm (tRUnit _).symm
  erw [Payload.wl_carry, Payload.via_carry] at wo
  exact wo.read

-- Commute an entry with the insertion at disjoint storage.
theorem pay_cell (e : Ent (M.R i) (M.bench i).A x y)
    (hx : x.g = g) (hy : y.g = h)
    (u : g + deg D = g') (w : h + deg D = h')
    (hv : (M.bench i).s.Supports s v)
    (he : (M.bench i).s.Supports r e.arr) (d : Disjoint r s) :
    e.port g h ≫ₐ roll v y.aux w = roll v x.aux u ≫ₐ e.port g' h' := by
  subst g h
  rw [e.port_trail (add_zero _) (add_zero _), e.port_trail u w,
    ← pin_reads v rfl w, ← pin_reads v rfl u,
    ← read_seq, ← read_seq, Ent.interchange e (pin v) (he.commute (support_pin v hv) d)]

end

variable {a b : Pkt (M.N i) Grade}

@[implicit_reducible]
def dial (a : Pkt (M.N i) Grade) (A : a.idx → Tokens) :
    Dial M i (retint a A) A (fun j => (a.term j).aux) :=
  ⟨.refl _, fun _ => Posture.refl _⟩

public structure Ready (a : Pkt (M.N i) Grade) (D : Tokens) : Prop where
  right (j) : deg (word (a.term j)) = (a.term j).g
  fresh (j) : Disjoint (word (a.term j)) D

abbrev expanded (a : Pkt (M.N i) Grade) (D : Tokens) (j) :=
  word (a.term j) ∪ D

abbrev chart (a : Pkt (M.N i) Grade) (D : Tokens) :=
  dial a (expanded a D)

namespace Ready

variable (h : Ready a D)

include h in
theorem ok (j) : deg (word (a.term j)) + deg D = deg (expanded a D j) :=
  (deg_union (h.fresh j)).symm

include h in
theorem add (j) : (a.term j).g + deg D = deg (expanded a D j) := by
  rw [← h.right j, h.ok j]

abbrev here := Dial.basic h.right

def raise : MatAt a (boost a D) :=
  h.here.paint (chart a D) (fun _ => v) h.ok

theorem gild (hv : Mint M i D v) (hd : 0 ≤ D.width) :
    GildUp M i (h.raise v) :=
  ⟨_, _, _, _, _, _, _, fun _ => hd, fun _ => hv, Dial.ink_paint ..⟩

end Ready

section
variable {J K : Type} [Fintype J] [Fintype K]
variable {A : J → Tokens} {B : K → Tokens} {X : J → M.N i} {Y : K → M.N i}
variable (r : Dial M i a A X) (s : Dial M i b B Y)

abbrev grid := r.cable.map (M.bench i).F

theorem cell (f : MatAt a b) (j k) :
    (grid r).cell (grid s) (M.fire i f) j k = r.entry s f j k :=
  r.cell ..

end

namespace Ready
variable (h : Ready a D) (l : Ready b D)

theorem diag :
    (grid h.here).Diagonal (grid (chart a D)) (fun j => roll v _ (h.ok j))
      (M.fire i (h.raise v)) := by
  have w := (h.here.ink_paint (chart a D) (fun _ => v) h.ok).writes
  intro j
  refine (grid (chart a D)).ext_in (fun k => ?_)
  erw [Mor.seq_assoc, ← Cable.cell, cell, Mor.seq_assoc]
  rcases eq_or_ne j k with rfl|n
  · erw [Cable.diag, Mor.seq_aid]
    exact (w.diag j).read
  · erw [Cable.off _ n, Mor.seq_zero]
    exact w.zero n

variable (f : MatAt a b)

include h l in
theorem ex (j k) :
    deg (expanded a D j) + ((b.term k).g - (a.term j).g) = deg (expanded b D k) := by
  rw [← h.add, add_right_comm, add_sub_cancel, l.add]

def lift : MatAt (boost a D) (boost b D) := fun j k =>
  Posture.write _ _ ((chart a D).pos j) ((chart b D).pos k) (f.at j k).payload
    (h.ex l j k)

theorem lift_entry (j k) :
    (chart a D).entry (chart b D) (h.lift l f) j k =
      (f.at j k).port (deg (expanded a D j)) (deg (expanded b D k)) := by
  have w : ((chart a D).pos j).Writes ((chart b D).pos k) (f.at j k).payload
      ((h.lift l f).at j k) := ⟨h.ex l j k, rfl⟩
  rw [(f.at j k).port_act w.gain]
  exact w.read

theorem here_entry (j k) :
    h.here.entry l.here f j k =
      (f.at j k).port _ _ :=
  ((f.at j k).port_blunt (h.right j) (l.right k)).symm

theorem sq (hv : (M.bench i).s.Supports s v) (hf : Hands M i r f) (d : Disjoint r s) :
    M.fire i f ≫ₐ M.fire i (l.raise v) =
      M.fire i (h.raise v) ≫ₐ M.fire i (h.lift l f) := by
  refine (h.diag v).square (l.diag v) (fun j k => ?_)
  rw [cell, cell, lift_entry, here_entry]
  exact pay_cell v _ (h.right j).symm (l.right k).symm _ _ hv (hf j k) d

end Ready

theorem tiny (f : MatAt a b) : ∃ r, (M.bench i).S.Tiny r ∧ Hands M i r f := by
  choose r rt h using fun j : a.idx × b.idx => (M.bench i).s.exists_tiny (f.at j.1 j.2).arr
  refine ⟨Finset.univ.sup r, ?_, fun j k => (h (j, k)).mono (Finset.le_sup (Finset.mem_univ _))⟩
  exact Finset.sup_induction (M.bench i).S.tiny_bot (fun _ h _ => h.sup) (fun j _ => rt j)

variable (supply : Spigot.Supply (M.bench i).rank)

public section

include supply in
theorem square (f : MatAt a b) (ha : Ready a D) (hb : Ready b D) (hd : 0 ≤ D.width) :
    ∃ x : MatAt a (boost a D) × MatAt b (boost b D) × MatAt (boost a D) (boost b D),
      GildUp M i x.1 ∧ GildUp M i x.2.1 ∧
      M.fire i f ≫ₐ M.fire i x.2.1 = M.fire i x.1 ≫ₐ M.fire i x.2.2 := by
  obtain ⟨r, t, h⟩ := tiny f
  obtain ⟨v, m, p⟩ := mint_bank supply ((M.bench i).S.bank_top.sdiff t) D
  exact ⟨⟨_, _, _⟩, ha.gild v m hd, hb.gild v m hd, ha.sq v hb f p h disjoint_sdiff_self_right⟩

variable {C : Tokens}

include supply in
theorem from_center (h : ∀ j, C ⊆ word (a.term j) ∪ D ∧
    C.width ≤ (word (a.term j) ∪ D).width) :
    ∃ f : MatAt (center a C) (boost a D), GildUp M i f := by
  let A := expanded a D
  choose v m _ using fun j => mint_bank supply (M.bench i).S.bank_top (A j \ C)
  have e (j) : C ∪ (A j \ C) = A j := Finset.union_sdiff_of_subset (h j).1
  have d (j) : deg C + deg (A j \ C) = deg (A j) := by
    rw [← deg_union Finset.sdiff_disjoint.symm, e]
  have nn (j) : 0 ≤ (A j \ C).width := by
    have L : C.width ≤ C.width + (A j \ C).width := by
      rw [← Tokens.width_union Finset.sdiff_disjoint.symm, e]
      exact (h j).2
    exact fun c => nonneg_of_le_add_right (L c)
  exact ⟨_, _, _, _, _, _, _, _, nn, m, (dial a _).ink_paint (chart a D) v d⟩

theorem back :
    ∃ f : MatAt (center b C) (center a C), HalfIso M i f := by
  obtain ⟨_, h, _⟩ := Straight.compare (p := center b C) (q := center a C)
    (M.bench i).S.bank_top (fun _ => rfl) (fun _ => rfl)
  exact ⟨_, h⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut
