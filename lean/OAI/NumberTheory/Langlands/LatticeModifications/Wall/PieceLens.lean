module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplitude
public import OAI.NumberTheory.Langlands.AG.GD.Portal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sundog
import OAI.NumberTheory.Langlands.AG.GD.FreshHull

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

open GD Rain Ordnance
variable {R : Roster} {S : Shape R}
  {D : Setting R}


lemma MarkerPiece.dry {O : Layer S} {Y : Special O} {D : Setting R} (p : MarkerPiece Y D) :
    Dry R.p p.space := by
  intro A x
  obtain ⟨y,rfl⟩ := p.cover_core x
  exact FLocal.of_forall fun φ => ⟨core R.p A,inferInstance,y,core.proj R.p A ≫ φ,map_comp ..⟩

namespace Clasp
variable (c : Clasp S) (X : Film D S) (e : (X.O.level : ℕ∞) ≤ c.l)
  (s : X.Y.gd.Pixel) (d : D.Stone)

def spot :=
  X.home c e d ∩ ptMap (X.leave c e) ⁻¹' s.set

abbrev lens := ((X.hearth c e).space.red (c.spot X e s d)).space
abbrev dial : GD (c.lens X e s d) := (X.hearth c e).gd.red _
abbrev see : c.lens X e s d ⟶ X.Y.space :=
  ((X.hearth c e).space.red _).ι ≫ X.leave c e
abbrev seeMap : (c.dial X e s d).Map X.Y.gd (c.see X e s d) :=
  ((X.hearth c e).gd.redMap _).trans (X.leaveMap c e)

/-- Compare framed pieces to finite marker technology. -/
def ClearAt (a : ℕ) : Prop :=
  ∃ u, Gate u (X.r.piece s a d).mapGD (c.seeMap X e s d)

variable {c X e s d}

lemma stable_spot (t : c.Taut X.screen e) :
    (X.hearth c e).gd.Stable (c.spot X e s d) :=
  (Film.stable_home t d).inter (s.stable.preimage (X.leaveMap c e))

lemma chart_spot [ChartedAPI R.k] (k : X.Tempered c e Set.univ) :
    Charted (c.lens X e s d) ∧ Charted (c.dial X e s d).arr := by
  have cl : IsLocallyClosed (c.spot X e s d) :=
    ⟨_,_,Film.isOpen_home k.taut d,s.closed.preimage (continuous_ptMap (X.leave c e)),rfl⟩
  have ch := k.charted.red cl
  have fr := k.fresh.red k.charted (stable_spot k.taut) cl
  exact ⟨ch,(fr.toAiry.arr ch).1⟩

private lemma locus_eq {D : Setting R} {O : Screen D S} {e : (O.level : ℕ∞) ≤ c.l}
    (k : c.Singleton O e) {d d' : D.Stone} (inc : c.locus O e d ⊆ c.locus O e d') :
    c.locus O e d = c.locus O e d' := by
  obtain ⟨p⟩ := k d
  obtain ⟨q⟩ := k d'
  refine Set.Subset.antisymm inc ?_
  intro x
  induction x using Pt.inductionField with
  | point K x =>
    intro h
    let y : c.markedSpace O e (CommAlgCat.of R.k K) :=
      ⟨(p.pick.app x.1.2,x.1.2),congrArg (fun f => Hom.app f x.1.2) p.over⟩
    refine (p.eq_iff x).mp ?_ ⊥
    have r := (q.eq_iff y).mpr fun t => inc ((p.eq_iff y).mp rfl t)
    exact r.symm.trans ((q.eq_iff x).mpr (by intro t; rwa [Subsingleton.elim t ⊥]))

lemma passes_piece (k : X.Tempered c e Set.univ)
    {L : EPicR s.gd} (rat : RealCoeff.Rational L)
    (a) (clear : ∀ d, c.ClearAt X e s d a)
    (dense : Dense {d | (X.r.piece s a d).gd.Radiant
      (EPicR.pull (X.r.sliceMap s a d) L)}) :
    c.Shine X e s L := by
  intro δ t ht
  obtain ⟨V,o,m,_,v⟩ := k.taut.near δ
  obtain ⟨d,hd,rad⟩ := dense.inter_open_nonempty V o.isOpen ⟨δ,m⟩
  have eq : X.home c e d = X.home c e δ :=
    congrArg (fun s => ptMap (X.wall c e) ⁻¹' s) (locus_eq (k.piece rfl) (v d hd).1)
  have spotEq : t = c.spot X e s d := ht.trans (by rw [spot,eq])
  clear ht
  subst t
  intro h
  obtain ⟨u,g⟩ := clear d
  have lift : Gate u (X.r.sliceMap s a d) (Crystal.restrict (X.leaveMap c e) h) :=
    Gate.restrict g
  exact lift.descend rat rad

end Clasp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
