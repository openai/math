module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeNat

/-! Joint movement tapes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type}
    (t : Trolley h M) {v w : h.seed}

abbrev slide (e : h.Edge v w) (p : h.tX.Packet) (q : h.tY.Packet) :
    Tape (x.machine m) (t.joint v p q) (t.joint w p q) :=
  ((e.shoot.tape.wl h.billX.stamp.batch).wr p.val.box).wr (t.wy q)

abbrev pan (v) (p p' : h.tX.Packet)
    (f : MX (x.machine m) p.val.box p'.val.box) (q) :
    Tape (x.machine m) (t.joint v p q) (t.joint v p' q) :=
  ((f.tape (x.viewer m).mask).wl (h.billX.stamp.batch.mul v.grain.box)).wr (t.wy q)

variable {t} {a b : Gilt t}

abbrev reel (g : Shift a b) (q) :
    Tape (x.machine m) (t.joint a.s a.x q) (t.joint b.s b.x q) :=
  (h.drive g.e a.x b.x g.f).wr (t.wy q)

lemma reel_split (g : Shift a b) (q) :
    reel g q = (slide t g.e a.x q).seq (pan t b.s a.x b.x g.f q) :=
  @Tape.wr_seq _ _ _ _ _ ((g.e.shoot.tape.wl h.billX.stamp.batch).wr a.x.val.box)
    ((g.f.tape (x.viewer m).mask).wl _) _

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
