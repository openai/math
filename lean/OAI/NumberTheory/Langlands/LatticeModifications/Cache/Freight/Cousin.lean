module

import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RevWire

/-! Tapes under revision -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


variable {p q r : Batch M.N} {s : Station I} {R : M.Revision}

def reprint (R : M.Revision) (f : Tape M p q) : Tape (M.revise R) p q :=
  fun i => (f.val i).clone (R i)

structure Cousin (s : Station I) (f : Tape M p q) (g : Tape (M.revise R) p q) : Prop where
  cover : s.TwinCover M R
  src : s.Holds p
  tgt : s.Holds q
  twin : ∀ᶠ i in s.U.f, (f.val i).Twin (g.val i)

theorem cousin (cv : s.TwinCover M R) (a : s.Holds p) (b : s.Holds q)
    (f : Tape M p q) : Cousin s f (reprint R f) where
  cover := cv
  src := a
  tgt := b
  twin := by
    filter_upwards [cv, a, b] with i h j k
    exact Mat.twin_clone _ h j k

namespace Cousin
variable {f : Tape M p q} {g : Tape (M.revise R) p q} (t : Cousin s f g)
include t

theorem seq {f' : Tape M q r} {g' : Tape (M.revise R) q r} (t' : Cousin s f' g') :
    Cousin s (f.seq f') (g.seq g') where
  cover := t.cover
  src := t.src
  tgt := t'.tgt
  twin := by
    filter_upwards [t.cover,t.src,t.tgt,t'.tgt,t.twin,t'.twin] with i h a b c j k
    exact j.seq k h a b c

theorem wl (x : s.Holds r) : Cousin s (f.wl r) (g.wl (M := M.revise R) r) where
  cover := t.cover
  src := x.mul t.src
  tgt := x.mul t.tgt
  twin := by
    filter_upwards [t.cover,t.src,t.tgt,x,t.twin] with i h a b c j
    exact j.wl h a b c

theorem wr (x : s.Holds r) : Cousin s (f.wr r) (g.wr r) where
  cover := t.cover
  src := t.src.mul x
  tgt := t.tgt.mul x
  twin := by
    filter_upwards [t.cover,t.src,t.tgt,x,t.twin] with i h a b c j
    exact j.wr h a b c

theorem uses {z : Region M} (h : f.Uses s.U z) : g.Uses s.U z := by
  filter_upwards [h,t.twin] with i h k
  exact fun a b => (k a b).subst (p := fun _ j => (M.bench i).s.Supports (z i) j) (h a b)

end Cousin

theorem cousin_band (cv : s.TwinCover M R) (a : s.Holds p) (b : s.Holds q)
    (d : Rib p q) : Cousin s d.band (d.band (M := M.revise R)) where
  cover := cv
  src := a
  tgt := b
  twin := by
    filter_upwards [cv,a,b] with i h a b
    intro x y
    simp only [Rib.band, Tape.val, PktPerm.hom]
    by_cases e : (d.val i).reindex x = y
    · subst y
      erw [Mat.rows_same, Mat.rows_same]
      exact Car.Twin.ofEq _ h _ _
    · erw [Mat.rows_ne _ _ e, Mat.rows_ne _ _ e]
      exact Car.Twin.zero (h.obj ((b y).sub (a x)))

