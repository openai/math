module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterSlot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Retinue.Gangway
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Word.Pair
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Slide

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
Transfer across words by a switch and a switch array. The resulting rank
identification is not asserted canonical.
-/

open Program

variable {p q r : e.Packet} {c : Course e} {flat : Prop}

/-- Matched to the slot of this word. -/
def Match (c : Course e) (flat : Prop) (y : Word e) (p : e.Packet) :=
  ∃ r, Slot y r ∧ rk p = rk r ∧ Equates c flat p r

namespace Retinue
variable {x : Word e} (a : Song x p) (d : Compatible p x.pkt)
    (y : Word e) (f : Compatible p y.pkt) (w : Away e.st x.text y.text)

include f w

lemma deck_compat (v) : Compatible y.pkt (deck a d v) := by
  refine y.compatible (((w.symm).join ?_).of (footprint a v))
  exact y.addr_eq ▸ (compat.mp f).symm

lemma slot : Slot y (pair (deck_compat a d y f w ⊥)) where
  tag := by
    change y.tag + (obj a ⊥).tag = y.tag
    rw [Retinue.bot_tag,add_zero]
  grade := .of_forall fun i k => by
    change deg (y.text i) + (((obj a ⊥).box i).term k.2).g = _
    rw [bot_grade,add_zero]

variable [RoofLaw] (z : c.Basics flat) (b : e.Basic)
include z b

include a d in
lemma transfer (h : Concert a) (ef : e.Even flat (payment x p))
    {g : Pulse M (together x.text y.text)} (sg : e.Switch (x.tag+y.tag) g)
    (eg : e.Even flat (x.tag+y.tag)) (l : e.head.lab y.tag = e.head.lab p.val.tag) :
    Match c flat y p := by
  have Y := deck_compat a d y f w
  have r v : rk p = rk (pair (Y v)) := by
    rw [rk_pair, show rk y.pkt = 1 from y.rank_eq,one_mul]
    exact congrArg (Filter.limUnder e.st.U.f) (wt a v).symm
  have sl := slot a d y f w
  refine ⟨_,sl,r ⊥,?_⟩
  have u := x.with_word y w
  have py := compat₂ (sym f) (sym u) d
  have u₁ : Comparing c p (pair (compat₂ d f u)) :=
    .trans (.ofIso (Edict.right b p).symm)
      ⟨_,(x.boot_pair y w g z b eg sg).whisk_iso _ _⟩
  have u₂ : Comparing c p (pair py) :=
    ((u₁.trans (.ofIso (assoc b d f u).symm)).trans (.ofIso (Edict.braid b _)))
  have u₃ : Comparing c p (pair (Y ⊤)) :=
    u₂.trans (.ofIso (whiskIso py (Y ⊤) (top_perm a d b).some.symm))
  have u₄ := boot_convoy z (candidate a d b h) ef
  have u₅ : Comparing c (pair (Y ⊥)) (pair (Y ⊤)) := ⟨_,u₄.whisk_iso (Y ⊥) (Y ⊤)⟩
  have lt (z : flat) : e.head.lab y.tag = c.test.label (pair (Y ⊤)) := by
    change _ = e.head.lab (y.tag + (obj a ⊤).tag)
    rw [top_tag]
    refine Eq.trans ?_ (b.heading.label_add ..).symm
    change _ = e.head.lab y.tag + e.head.lab (payment x p)
    rw [ef z, add_zero]
  refine (u₃.equates (fun z => l.symm.trans (lt z)) (r _)).trans
    (u₅.equates ?_ ((r _).symm.trans (r _))).symm
  exact fun z => (congrArg e.head.lab sl.tag).trans (lt z)

end Retinue

variable [RoofLaw] (a : c.Basics flat) (b : e.Basic)
include a b

lemma matched (t : e.Turns flat) (y : Word e)
    (d : Away e.st y.text (addr p)) (l : e.head.lab y.tag = e.head.lab p.val.tag) :
    Match c flat y p := by
  obtain ⟨s,k,w,u,⟨g,sg⟩,ar,eg⟩ := t _ _ y.ok p.ok d l
  let x : Word e := ⟨s,k⟩
  obtain ⟨f,h⟩ := Retinue.exists_concert (x := x) (p := p) ar
  refine Retinue.transfer f (sym (x.compatible u)) y (sym (y.compatible d)) w a b h ?_ sg eg l
  intro v
  have add (z) : e.head.lab (x.tag + z) = e.head.lab x.tag + e.head.lab z :=
    b.heading.label_add ..
  unfold Retinue.payment
  rw [add, ← l, ← add]
  exact eg v

lemma split_match {y}
    (h : Match c flat y p) (k : Match c flat y q) (m : Match c flat y r)
    (w : rk p = rk q + rk r) :
    Nonempty (c.test.gen.obj p ≅ c.test.gen.obj q ⊞ c.test.gen.obj r) := by
  obtain ⟨_,hp,u,i⟩ := h
  obtain ⟨_,hq,v,j⟩ := k
  obtain ⟨_,hr,z,k⟩ := m
  have t := hq.tag.trans hr.tag.symm
  have e := Slot.of_rank a b hp (hq.sum hr)
    (by rw [rk_plus, ← u, ← v, ← z, w])
  exact ⟨(i.trans e).iso.some ≪≫ Plus.split t b (gen c) ≪≫
    biprod.mapIso j.iso.some.symm k.iso.some.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
