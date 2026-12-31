module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.IllumSwim

/-! # Gliding through kite strings -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG
variable {I : Type} [Serre.Available.{0}]
open _root_.Filter
omit [Serre.Available] in
theorem rib_swarm {M : Machine I} {a b : PIT.Batch M.N} {s : PIT.Station I} {w : Qty}
    (d : Rib a b) (h : Swarm s w b) : Swarm s w a := by
  have e : a.use = b.use := by
    funext i
    ext t
    simp only [Batch.use, Finset.mem_biUnion, Finset.mem_univ, true_and,word]
    rw [← (d.val i).reindex.exists_congr_right]
    simp only [(d.val i).degree]
  refine ⟨⟨?_,e.symm ▸ h.allowed,e.symm ▸ h.spare⟩,h.white,?_⟩
  · obtain ⟨y,k,r⟩ := h.width
    refine ⟨y,k,r.mono (fun i ri j => ?_)⟩
    dsimp only [word]
    rw [(d.val i).degree]
    exact ri _
  obtain ⟨c,q⟩ := h.markers
  refine ⟨c,q.mono ?_⟩
  rintro i ⟨m,t,v⟩
  refine ⟨m ∘ (d.val i).reindex,fun j => ?_, (le_of_eq ?_).trans v⟩
  · rw [word,(d.val i).degree]
    exact t _
  · refine Fintype.sum_equiv (d.val i).reindex _ _ (fun j => ?_)
    exact congrArg (· * _) (((M.bench i).iso_iff _ _).mp
      ⟨(M.bench i).F.iso ((d.val i).iso j)⟩)

namespace Crossing
variable {f : Starlight} {U : UFrame I} (r : Crossing f U)
variable [DayLaw] [Forge.DialLaw]
open Probe
open Cuisine Cuisine.Tide

variable {w : Qty} (h : r.F.White w)

abbrev bead (w : Qty) : r.shoot.Dot := ⟨r.left.root,r.line w⟩

lemma bead_live (h : r.F.White w) : (r.bead w).Live :=
  (Punch.Dot.live_iff (r.bead w) r.B₂.stamp).mp (r.tgtEye h).live

include h in
lemma width : (r.bead w).body.tag.width = w := by
  change 0 + (r.tgtEye h).w = w
  rw [zero_add,r.tgtW]

variable [Bare.Hand] {k : r.Kite} (o : r.Opens k)

abbrev string := (r.loft o).string (r.bead_live h)

lemma glide_eq (e : climbs (f.years I) r.m r.n U (r.srcEye h).batch) :
    r.glide o h = (climb e).trans (r.string h o).iso.symm :=
  rfl

def Tug (w : Qty) (firm : Prop) {x y} (g : Tape (f.press r.n) x y) :=
  Swarm (r.n.station U r.G) w ((r.bead w).atBatch x) ∧
  Swarm (r.n.station U r.G) w ((r.bead w).atBatch y) ∧
  (firm → Hardy (r.n.station U r.G) (f.lamp r.n) ((r.bead w).leg g))

omit [Bare.Hand] in
lemma shallow (o : r.Opens k) (h : r.F.White w) :
    k.Rig (fun g => r.Tug w False g) := by
  refine PIT.Kite.Rig.map (o.blows _ _ (r.taut.draft (r.bead_live h))
    (r.taut.fits r.placed _) (r.taut.fits r.tgt.toPlaced _)) ?_
  rintro x y g ⟨p,q,-⟩
  rw [r.width h] at p q
  exact ⟨rib_swarm ((r.bead w).reel _) p,rib_swarm ((r.bead w).reel _) q,False.elim⟩

omit [Bare.Hand] [Forge.DialLaw] in
lemma pullLeg {firm x y} {g : Tape (f.press r.n) x y} (u : r.Tug w firm g)
    (δ : IsoA ((r.bead w).looks r.v₂ x) ((r.bead w).looks r.v₂ y))
    (e : (r.bead w).glance r.v₂ g = δ.hom) :
    f.Wnd U r.n r.G firm w ((r.bead w).atBatch x) ((r.bead w).atBatch y) δ :=
  Route.edge u.1 u.2.1 ⟨_,e,u.2.2⟩

lemma stringRoute {firm} (t : k.Rig (fun g => r.Tug w firm g)) :
    f.Wnd U r.n r.G firm w ((r.bead w).atBatch r.B₂.stamp.batch)
      ((r.bead w).atBatch r.target.stamp.batch) (r.string h o).iso :=
  let z := r.string h o
  Route.trans (r.pullLeg t.1 z.la rfl) <|
    Route.trans (Route.symm (r.pullLeg t.2.1 z.lm rfl)) <|
      Route.trans (r.pullLeg t.2.2.2 z.rm rfl) (Route.symm (r.pullLeg t.2.2.1 z.rb rfl))

omit [Serre.Available] [DayLaw] [Forge.DialLaw] [Bare.Hand] in
private lemma little {C : Ac} {x y z : C} (p : IsoA y z → Prop) (c : IsoA x y)
    (i : IsoA x z) (j : IsoA y z) (e : i = c.trans j) (h : p j) :
    p (c.symm.trans i) := by rw [e, ← IsoA.trans_assoc,IsoA.symm_trans_self,IsoA.refl_trans]; exact h

include o in
lemma dip {firm} (t : ∀ w, r.F.White w → k.Rig (fun g => r.Tug w firm g)) : r.Dip firm := by
  exact ⟨k,o,fun w h e =>
    little _ _ _ _ (r.glide_eq h o e) (Route.symm (r.stringRoute h o (t w h)))⟩


end Crossing

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
