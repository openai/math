module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Snap
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

/-! Pose in front of the scanner. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
    [Serre.Available.{0}] {D : Gleaner x U m}

variable (x U F m)

abbrev scanVal := (venue x U F m).C.Obj

abbrev box (v) (p : (test x U F m).Packet) := ((bill x U F m).plate v p.val).box

abbrev live := (bill x U F m).roll.live

variable {x U F m} (d : Draw x U F m D)
    {v w : (bill x U F m).seeds.Obj} {p p' : (test x U F m).Packet} {s t : scanVal x U F m}

abbrev postMeal (i : s ≅ (gen x U F m).obj v) (h : live x U F m v p) :
    (see x U F m D p).obj s ≅ photo U (x.lamp m) D (box x U F m v p) :=
  (see x U F m D p).mapIso i ≪≫ take d v p h

/-- A tape inducing the indicated receipt isomorphism. -/
def Pose (i : s ≅ (gen x U F m).obj v)
    {a : Batch (x.machine m).N} (k : Tape (x.machine m) (box x U F m v p) a)
    (r : (see x U F m D p).obj s ≅ photo U (x.lamp m) D a) : Prop :=
  ∃ h, r.hom = (postMeal d i h).hom ≫ snap U (x.lamp m) D k

abbrev gesture (e : (bill x U F m).seeds.edge v w) (p : (test x U F m).Packet) :=
  ((bill x U F m).edgeMX e p).tape (x.viewer m).mask

lemma line (e : (bill x U F m).seeds.edge v w)
    (h : live x U F m v p) (h' : live x U F m w p) :
    (see x U F m D p).map ((gen x U F m).map e) ≫ (take d w p h').hom =
    (take d v p h).hom ≫ snap U (x.lamp m) D (gesture e p) :=
  d.naturality e p h h'

abbrev viewPacket (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) (D : Gleaner x U m) :=
  (look x U F m D).h ⋙ (test x U F m).observe _

abbrev bend (D : Gleaner x U m) (s : scanVal x U F m) (f : p ⟶ p') :
    (see x U F m D p).obj s ⟶ (see x U F m D p').obj s :=
  ((viewPacket x U F m D).obj s).map f

lemma leanPacket (u : s ⟶ t) (f : p ⟶ p') :
    bend D s f ≫ (see x U F m D p').map u = (see x U F m D p).map u ≫ bend D t f :=
  ((viewPacket x U F m D).map u).naturality f

abbrev prog (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  (bill x U F m).edict.program

abbrev swipe (v) (p p' : (test x U F m).Packet) (f) :=
  ((bill x U F m).packetMX v p p' f).tape (x.viewer m).mask

lemma swish (c : (bill x U F m).Cast) {f}
    (g : (prog x U F m).Go false p.val p'.val f)
    (h : live x U F m v p) (h' : live x U F m v p') :
    bend D ((gen x U F m).obj v) ((prog x U F m).arrow p p' f) ≫ (take d v p' h').hom =
    (take d v p h).hom ≫ snap U (x.lamp m) D (swipe v p p' f) :=
  ((d.vertex v).naturality ((prog x U F m).arrow p p' f) h h').trans
    (congrArg (fun k => (take d v p h).hom ≫ D.up.map k) (c.map v g h h'))

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
