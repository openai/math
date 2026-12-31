module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Whistle
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.Eval

/-! # Sound of an annual scalar -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Pocket

namespace Starlight
variable {f : Starlight} (s : f.Note)

lemma natural {X Y : f.B.N} (g : Mor X Y) :
    f.B.F.map g ≫ₐ f.tune s Y =
      f.tune s X ≫ₐ f.B.F.map g :=
  play_nat _ _ (f.t.contract.map g) s


lemma left (X Y : f.B.N) :
    f.B.A.wl X (f.tune s Y) = f.tune s (X ⊗ₒ Y) := by
  apply (f.W.F.iso (f.t.contract.mul X Y)).hom_isIso.cancel_left.mp
  have h := f.W.pull_wl f.t.contract (ringBell s (f.t.contract Y)) X
  rw [wl_bell] at h
  exact h.symm.trans (play_nat _ _ _ s).symm

lemma right (X Y : f.B.N) :
    f.B.A.wr (f.tune s X) Y = f.tune s (X ⊗ₒ Y) := by
  apply (f.W.F.iso (f.t.contract.mul X Y)).hom_isIso.cancel_left.mp
  have h := f.W.pull_wr f.t.contract (ringBell s (f.t.contract X)) Y
  rw [wr_bell] at h
  exact h.symm.trans (play_nat _ _ _ s).symm

private abbrev trilling {R : Graded f.B.N Grade} {p : Pkt f.B.N Grade} (g : Mat R f.B.A p p) :=
  g.Shank (fun _ => f.tune s _)

private lemma trilled {R : Graded f.B.N Grade} {p : Pkt f.B.N Grade} {g : Mat R f.B.A p p}
    (h : trilling s g) : g.eval = f.tune s (p.val R) := by
  apply Mat.eval_ext
  intro i j
  rw [← Mor.seq_assoc,natural,Mor.seq_assoc]
  by_cases e : i = j
  · subst j
    erw [h.diag,Ent.ofEq,Ent.eval,Car.act_regrade,Car.act_pure,right,Pkt.map_diag,Mor.seq_aid]
    rfl
  · rw [h.off i j e,Ent.eval_zero,p.map_off _ _ e,Mor.seq_zero]


private lemma trillingL {R : Graded f.B.N Grade} {p : Pkt f.B.N Grade} {g : Mat R f.B.A p p}
    (h : trilling s g) (q) : trilling s (g.wl q) := by
  convert h.wl q using 1
  ext i
  exact (left s _ _).symm

private lemma trillingR {R : Graded f.B.N Grade} {p : Pkt f.B.N Grade} {g : Mat R f.B.A p p}
    (h : trilling s g) (q) : trilling s (g.wr q) := by
  convert h.wr q using 1
  ext i
  exact (right s _ _).symm
end Starlight

open Starlight


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

variable (e : Spool f U)

/-- Effect of the song on a passive wire. -/
abbrev chord (s : f.Song I) (X : f.A U) : Mor (f.see U X) (f.see U X) :=
  (U.ranked (fun _ => f.W.C)).map _ _ fun i =>
    ringBell (s i) (X.rep i)

abbrev Spool.chime (s : f.Song I) :=
  (e.socket f.regionSeed).yearly s

omit [Db.Law] in
lemma chord_chime (s : f.Song I) (X : f.A U) :
    chord s X = ringBell (e.chime s) X :=
  (e.play f.regionSeed X s).symm

variable {g : Focus O} {a : O.Scope}

private lemma trill (s : f.Song I) (i : a.Eye) :
    g.l.read i.live i.live (O.fol.stroke (O.note s) i.p) =
      chord s (g.ambient i) := by
  refine (U.ranked _).map_congr _ _ (fun t => ?_)
  apply trilled
  refine trillingR _ (trillingL _ ?_ _) _
  constructor
  · intro
    rfl
  · intro i j h
    exact False.elim (h (by cases i; cases j; rfl))

lemma Focus.sounds (v : g.Sharp) (s : f.Song I) (i : a.Eye) :
    (g.Γ i.p).map (O.song s) ≫ₐ g.col i = g.col i ≫ₐ chord s (g.ambient i) := by
  rw [← trill (g := g)]
  exact Focus.stroke v (O.note s) i.p _ _

lemma Lens.toll (r : Lens g) (v : g.Sharp) (s : f.Song I) (i : a.Eye) :
    (r.read i).hom ≫ₐ (g.Γ i.p).map (O.song s) =
      ringBell (e.chime s) (r.wire i) ≫ₐ (r.read i).hom := by
  apply (g.mono v _ _ i.live).cancel.mp
  erw [Mor.seq_assoc,Mor.seq_assoc,r.via,Focus.sounds v,← Mor.seq_assoc,r.via,chord_chime e]
  exact play_nat _ _ _ _


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
