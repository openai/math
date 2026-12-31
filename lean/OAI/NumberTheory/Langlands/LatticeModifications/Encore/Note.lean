module

public import OAI.NumberTheory.Langlands.PerformanceInsert

import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Twin

/-!
# Seeing the note in a row

An active rendering for an object installs a frame on any of its
acted objects; use it to identify an audible comparison.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Encore

open Active ActionA
open scoped Ac

variable {A C E : Ac.{0}} [Tensor A] {F : AF A E} {s : ActionA C A}
    {t : ActionA E A} {G : AF C E} (m : s.ModData t G)
    (z : (regular A).ModData t F) (d : Active F)
    {x y : C} {a b X Y : A}

/-- From an observation row, the one after acting. -/
def overtone (i : Mor (G x) (F X)) (a : A) :
    Mor (G (s x a)) (F (X ⊗ₒ a)) :=
  (m.move _ _).inv ≫ₐ z.aug i a

/-- The row hears the comparison as the designated active arrow. -/
def Note (i : Mor (G x) (F X)) (w : Mor (F a) (F b))
    (u : Mor (s x a) (s x b)) :=
  G.map u ≫ₐ overtone m z i b = overtone m z i a ≫ₐ d.wl X w

/-- Overtone via iso. -/
def clef (i : IsoA (G x) (F X)) (a) :
    IsoA (G (s x a)) (F (X ⊗ₒ a)) :=
  (m.move ..).symm.trans (((t.right a).iso i).trans (z.zip ..))

lemma clef_hom (i : IsoA (G x) (F X)) (a) :
    (clef m z i a).hom = overtone m z i.hom a := rfl

variable {d} {i : Mor (G x) (F X)} {j : Mor (G y) (F Y)}

lemma overtone_change (e : z.active = d) {f : Mor x y} {g}
    (h : G.map f ≫ₐ j = i ≫ₐ g) (a) :
    G.map (s.map f (aid a)) ≫ₐ overtone m z j a =
      overtone m z i a ≫ₐ d.wr g a := by
  apply (m.move x a).hom_isIso.cancel_left.mp
  rw [← raₐ% m.natural]
  unfold overtone
  rw [Mor.seq_assoc (m.move _ _).inv, raₐ% IsoA.hom_inv, raₐ% IsoA.hom_inv,
    z.aug_map h,e]

lemma overtone_map (e : z.active = d) {k : Mor (G x) (F Y)} {g}
    (h : i ≫ₐ g = k) (a) :
    overtone m z i a ≫ₐ d.wr g a = overtone m z k a := by
  have h' : G.map (aid x) ≫ₐ k = i ≫ₐ g := by simp [h]
  simpa using (overtone_change m z e h' a).symm

lemma wr_piece (d : Active F) {g : Mor (F X) (F Y)} (p : Piece g) (b) :
    Piece (d.wr g b) :=
  let ⟨h,hh⟩ := p
  ⟨d.wr h b, by rw [← d.wr_seq,hh,d.wr_aid]⟩

variable {m z} {w : Mor (F a) (F b)}
    {u : Mor (s x a) (s x b)} {v : Mor (s y a) (s y b)}

lemma Note.pull (e : z.active = d)
    {f : Mor x y} {g}
    (h : G.map f ≫ₐ j = i ≫ₐ g)
    (p : Piece g) (c : d.Commute g w)
    (r : s.map f (aid a) ≫ₐ v = u ≫ₐ s.map f (aid b))
    (k : Note m z d j w v) :
    Note m z d i w u := by
  apply (wr_piece d p b).cancel
  unfold Note at k
  rw [Mor.seq_assoc,← overtone_change m z e h,← raₐ% G.map_seq,← r,raₐ% G.map_seq,
    k,raₐ% overtone_change m z e h,c.eq,Mor.seq_assoc]

lemma Note.smaller (e : z.active = d) {g : Mor (F X) (F Y)}
    (p : Piece g) (c : d.Commute g w)
    (k : Note m z d (i ≫ₐ g) w u) :
    Note m z d i w u :=
  k.pull (f := aid x) e (by simp) p c (by simp)

lemma Note.smaller_after (e : z.active = d) {g : Mor (F X) (F Y)}
    (p : Piece g) (c : d.Commute g w)
    {c' f} (k : Note m z d (overtone m z (i ≫ₐ g) c') w f) :
    Note m z d (overtone m z i c') w f :=
  Note.smaller e (wr_piece d p c') (c.wr_left c')
    (by rwa [overtone_map m z e (Eq.refl (i ≫ₐ g))])

/-- In the battery case this gives the frame for the
comparison from the object itself. -/
lemma Note.ring {w : Mor (F (tUnit A)) (F b)} {u}
    (h : Note m z d i w u) :
    G.map ((s.unit x).inv ≫ₐ u) ≫ₐ overtone m z i b =
      i ≫ₐ F.map (tRUnit X).inv ≫ₐ d.wl X w := by
  unfold Note at h
  have a : G.map (s.unit x).hom ≫ₐ i =
      overtone m z i _ ≫ₐ F.map (tRUnit X).hom := by
    apply (m.move x (tUnit _)).hom_isIso.cancel_left.mp
    rw [raₐ% m.unit, overtone, Mor.seq_assoc, raₐ% IsoA.hom_inv, z.aug_unit]
  apply (G.map_isIso (s.unit x).hom_isIso).cancel_left.mp
  rw [← raₐ% G.map_seq,raₐ% IsoA.hom_inv,h,raₐ% a,
    ← raₐ% F.map_seq,IsoA.hom_inv,F.map_aid,Mor.aid_seq]


lemma overtone_join (m : s.ModData t G) (z : (regular A).ModData t F)
    (i : Mor (G x) (F X)) (c a) :
    G.map (s.assoc x c a).hom ≫ₐ overtone m z i (c ⊗ₒ a) =
      overtone m z (overtone m z i c) a ≫ₐ F.map (tAssoc X c a).hom :=
  Tale.Tie.join m z i c a

/-- Compress a double action note via associators. -/
lemma Note.octave {c} {f} (k : Note m z d (overtone m z i c) w f) :
    Note m z d i (d.wl c w)
      ((s.assoc x c a).inv ≫ₐ f ≫ₐ (s.assoc x c b).hom) := by
  apply (G.map_isIso (s.assoc x c a).hom_isIso).cancel_left.mp
  unfold Note at k
  rw [← raₐ% G.map_seq,raₐ% IsoA.hom_inv,G.map_seq,Mor.seq_assoc,overtone_join,raₐ% k,
    d.wl_assoc,raₐ% overtone_join]

end OAI.NumberTheory.Langlands.LatticeModifications.Encore
