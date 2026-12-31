module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Combo

/-!
# Synchronizing tracks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open _root_.Topology
open Filter hiding map_top map_bot map_inf map_sup

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

namespace Tour

variable [Finite R] {s : Song Q} {a : Tour W}
  {x y : Label a.S s.A}

/-- Joint atom matched on a horizontal flag and both labels split it. -/
lemma Best.sync {m : a.Session} (h : a.Best m)
    (g : s.Sharp W) (hx : a.Track s x) (hy : a.Track s y) (k : a.Mixed x y)
    (d e) :
    ∃ v w, IsCompl v w ∧ a.Flat v ∧ a.Flat w ∧
      x.Splits v ∧ x.Splits w ∧ y.Splits v ∧ y.Splits w ∧
      v ⊓ x.atom d = x.atom d ⊓ y.atom e ∧
      v ⊓ y.atom e = x.atom d ⊓ y.atom e := by
  have X := h.full g hx
  have Y := h.full g hy
  have c := k.compatible m hx hy
  have o := h.optimal
  obtain ⟨w,b,f,u,z⟩ := c.mark_compl X Y o d e
  refine ⟨_,w,b,h.flat (o.hull_flat _),h.flat f,
    c.mark_splits_left X o d e,u,c.mark_splits Y o d e,z,c.sync X Y o g.inj d e,?_⟩
  rw [inf_comm (x.atom d)]
  exact c.symm.sync Y X o g.inj e d

lemma Best.patch {m : a.Session} (h : a.Best m)
    (g : s.Sharp W) (hx : a.Track s x) (hy : a.Track s y) (k : a.Mixed x y)
    (C : Set s.A) :
    ∃ f : s.A → a.H, y.cell C = ⨆ d, a.hs (f d) ⊓ x.atom d := by
  have one (d : s.A) :
      ∃ v, x.Splits (a.hs v) ∧ a.hs v ⊓ x.atom d = x.atom d ⊓ y.cell C := by
    refine (k.here.symm.atom d).cell_induction
      (fun z => ∃ v, x.Splits (a.hs v) ∧ a.hs v ⊓ x.atom d = z) C ?_ ?_ ?_
    · refine ⟨⊥,?_,?_⟩
      · rw [map_bot]; exact x.splits_bot
      · rw [map_bot,bot_inf_eq]
    · rintro _ _ ⟨u,sp,rfl⟩ ⟨v,sq,rfl⟩
      refine ⟨u ⊔ v,?_,?_⟩
      · rw [map_sup]; exact sp.sup sq
      · rw [map_sup]; exact (sp {d}).distrib (sq _)
    · intro e _
      obtain ⟨_,_,_,⟨v,rfl⟩,_,z,_,_,_,t,_⟩ := h.sync g hx hy k d e
      exact ⟨v,z,t⟩
  choose f _ e using one
  refine ⟨f,?_⟩
  simp only [e]
  exact le_antisymm ((k.here C).test (fun d => le_iSup_of_le d (inf_comm ..).le))
    (iSup_le fun _ => inf_le_right)

end Tour

def Label.agree {L A : Type} [CompleteLattice L] (x y : Label L A) :=
  ⨆ d, x.atom d ⊓ y.atom d

namespace Tour

lemma Mixed.symm {a : Tour W} {A : Type} {x y : Label a.S A} (k : a.Mixed x y) :
    a.Mixed y x := ⟨k.here.symm,k.reverse,k.forward⟩

variable [Finite R] {s : Song Q} {a : Tour W}
  {x y : Label a.S s.A}

lemma Best.agree_le {m : a.Session} (h : a.Best m)
    (g : s.Sharp W) (hx : a.Track s x) (hy : a.Track s y) (k : a.Mixed x y)
    (p j) : (a.ear p 0 x).agree (a.ear p j x) ≤ (a.ear p 0 y).agree (a.ear p j y) := by
  unfold Label.agree
  refine iSup_le (fun d => ?_)
  refine (((k.reverse p 0).atom d).inf ((k.reverse p j).atom d)).test fun e =>
    le_iSup_of_le e (le_inf inf_le_right ?_)
  change a.read p 0 (x.atom d) ⊓ a.read p j (x.atom d) ⊓ a.read p 0 (y.atom e) ≤ a.read p j (y.atom e)
  obtain ⟨v,_,_,f,_,_,_,_,_,t,_⟩ := h.sync g hx hy k d e
  refine le_trans (b := a.read p j (v ⊓ x.atom d)) ?_ ?_
  · rw [map_inf,f.read]
    refine le_inf ?_ (inf_le_left.trans inf_le_right)
    rw [inf_right_comm,← map_inf,← t,map_inf]
    exact inf_le_left.trans inf_le_left
  · rw [t,map_inf]; exact inf_le_right

end Tour

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
