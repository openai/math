module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Returns

/-!
# Downstage

Any move on the unary notice gives a square: after the air haze,
the window is the entire reduction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

namespace Poster

variable [Serre.Available.{0}] (o) (p q : Poster x w)

abbrev platform := o.till.ports p.notice

lemma raised : (platform o p).hi x.wharf.st.U = ⊤ := by
  have g := o.awards.high p.width p.white
  rw [← p.yaw] at g
  have e := (subtle_iff_air ..).mp ((p.audit o).order g)
  have l := (subtle_iff_air ..).mp (p.audit o).top.2
  rw [Fuse.cut_top] at l
  exact top_unique (l.trans e)

lemma flush : (platform o p).lo x.wharf.st.U =
    ((haze x.wharf.st.U o.till.ink).depth ((platform o p).base x.wharf.st.U)).range := by
  apply le_antisymm
  · have g := o.awards.low p.width p.white
    rw [← p.yaw] at g
    have e := (subtle_iff_air ..).mp ((p.audit o).order g)
    have ok : Compat (xst x) U.τ := Eventually.of_forall fun i =>
      (o.awards.unary.full i).wr
    have l := (subtle_iff_air ..).mp ((p.audit o).push ⊤ ok).1
    rw [Fuse.cut_push] at l
    exact (e.trans l).trans (Mor.push_le_range ..)
  · have k := (p.rules o).good.deep
    rw [p.raised o,Mor.push_top] at k
    exact k

abbrev pane := (p.rules o).good.sq

abbrev below (m : MX B p.notice.box q.notice.box) :=
  o.till.airMap x.wharf.st m

abbrev cue (m : MX B p.notice.box q.notice.box) :=
  o.hearer.map p.notice q.notice m

lemma square (m : MX B p.notice.box q.notice.box) :
    (pane o p).Square (pane o q) (below o p q m)
      ((light x.wharf.st.U o.till.ink).map (cue o p q m)) := by
  refine (p.rules o).good.square (q.rules o).good (o.till.map m) ?_ ?_
  · rw [q.raised o]
    exact le_top
  · rw [p.flush o,q.flush o,← Mor.range_seq,← Fog.natural]
    exact Mor.range_seq_le ..

lemma cue_id : cue o p p (MX.id _ _) = aid _ := by
  apply (light_sat x.wharf.st.U o.till.ink).faithful
  rw [AF.map_aid]
  refine (square o p p _).unique ?_
  rw [below,Viewer.airMap_id]
  exact Sq.square_aid _

lemma cue_seq (q' : Poster x w)
    (m : MX B p.notice.box q.notice.box)
    (n : MX B q.notice.box q'.notice.box) :
    cue o p q' (m.seq n) = cue o p q m ≫ₐ cue o q q' n := by
  apply (light_sat x.wharf.st.U o.till.ink).faithful
  rw [AF.map_seq]
  refine (square o p q' _).unique ?_
  rw [below,Viewer.airMap_seq]
  exact (square o p q m).seq (square o q q' n)

end Poster
end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
