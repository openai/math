module

public import OAI.NumberTheory.Langlands.AG.GD.Comb
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPole

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Key

/-!
Transport between high pieces at equal address.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


open Shape
namespace Eon.Valid

variable {R : Roster} {S : Shape R} {a : ℕ} {q q' : Eon} {A : R.Alg}
variable (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I)

abbrev team (h : q.Valid S a) (i : R.I) :=
  (GD.discrete _).restrict (h.assigned i)

abbrev teamwork (h : q.Valid S a) (i : R.I) : (h.ppAct i).gd.Map (h.team i) (𝟙 _) :=
  (h.assignedMap i).lift _ rfl

lemma agree (z : (h.team i).arr A) : (h.assigned i).app z.left = (h.assigned i).app z.right :=
  z.edge.src.symm.trans z.edge.tgt

abbrev toward (h : q.Valid S a) (i : R.I) : h.piece i ⟶ latSpace R.p R.k R.n R.E :=
  pb.fst .. ≫ uBranch.origin ..

/-- Mid-precision turn arrow on team. -/
structure Teeth (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I) where
  F : (h'.team i).Map (R.turn (S.throttle q.m)) (h'.toward i)
  fly {A : R.Alg} (z : (h'.team i).arr A) :
    (h.sideAct i).Flies (F.arr.app z)
      ((h.lower h' e i).app z.left).1.1 ((h.lower h' e i).app z.right).1.1
  match_turn {A : R.Alg} (z : (h'.ppAct i).gd.arr A) :
    F.arr.app ((h'.teamwork i).arr.app z) =
      (h.chime i).arr.app ((S.forgetMap (l_le e)).arr.app z.1.1)

open uBranch

lemma teeth (g : S.throttle q.m + a + a ≤ q'.t) : Nonempty (h.Teeth h' e i) := by
  let p : h'.piece i ⟶ _ := pb.fst .. ≫ pole marked.mapsBounded_piece g
  let t := taut q.t q.m (S.coreSub a i).ι
  have b {A : R.Alg} (x : h'.piece i A) :
      (h.sideAct i).Flies (p.app x) ((h.lower h' e i).app x).1.1
        (t.app ((h'.assigned i).app x).1) := by
    show (h.sideAct i).Flies _ _ (t.app x.1.1.1.2)
    rw [show t = _ from rfl, ← move_pole marked.mapsBounded_piece g (h.safe i)
      (S.room q.m i) (t_le e) (m_le e)]
    exact .mk _
  obtain ⟨F,hF⟩ := GD.exists_comb (I:=h'.team i) (G:=R.turn (S.throttle q.m))
    (h'.toward i) p (by ext A x; exact pole_src_app marked.mapsBounded_piece g x.1.1) (by
      ext A z
      exact (b z.left).edge.tgt.trans (by rw [h'.agree i z]; exact (b z.right).edge.tgt.symm))
  refine ⟨⟨F, fun z => (hF z).flies (b z.left) (by rw [h'.agree i z]; exact b z.right), ?_⟩⟩
  intro A z
  refine ((hF ((h'.teamwork i).arr.app z)).unique ?_).trans
    (congrArg (·.app z.1.1) (h.chime_lower h' e i))
  let tmap := pole (marked.mapsBounded_piece (p:=R.p) (k:=R.k) (σ:=R.σ) (w:=(S.profile i).word))
    (l:=q'.m) g
  suffices ∀ j d d', (h'.sideAct i).Flies j d d' →
      (R.turn _).Tooth ((isoJet.lower (S.throttle_mono (m_le e))).app j)
        (tmap.app (A:=A) d) (tmap.app d') by
    exact this _ _ _ (((h'.ppAct i).flies z).push (h'.ppAct_side i))
  rintro j d d' ⟨r⟩
  exact ⟨_,pole_move marked.mapsBounded_piece g (h'.safe i) (S.room _ i) _ j d r⟩

lemma flies_trim [Subsingleton R.I] (i : R.I) {m : ℕ∞} {x y : S.uTrim m A} {j}
    (s : (S.turnAct m i).Flies j (x.1 i) (y.1 i)) (u : x.2 = y.2) :
    (S.steer m).Flies (fun _ => j) x y := by
  have e : (R.taxi (S.throttle m)).src.app (fun _ => j) = (S.foot m).app x := by
    funext k; rw [Subsingleton.elim k i]; exact s.edge.src
  suffices (S.steer m).act (fun _ => j) x e = y from this ▸ .mk e
  refine Prod.ext (funext fun k => ?_) u
  rw [Subsingleton.elim k i]
  exact GD.Action.Flies.unique (.mk _) s

abbrev record (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I) :=
  h.lower h' e i ≫ pb.snd ..

namespace Teeth
variable {h h' e i} (T : h.Teeth h' e i)

lemma fly_trim [Subsingleton R.I] (z : (h'.team i).arr A) :
    (S.steer q.m).Flies (fun _ => T.F.arr.app z)
      ((h.record h' e i ≫ S.run h.fits).app z.left)
      ((h.record h' e i ≫ S.run h.fits).app z.right) := by
  apply flies_trim i
  · have g := (T.fly z).push (equivariant_piece _ _ _ (h.safe i) (S.room _ i))
    rw [((h.lower h' e i).app z.left).2, ((h.lower h' e i).app z.right).2] at g
    exact g
  · have g := congrArg Prod.snd (show (h.lower h' e i ≫ h.assigned i).app z.left =
      (h.lower h' e i ≫ h.assigned i).app z.right by rw [lower_assigned]; exact h'.agree i z)
    exact g

def parade (T : h.Teeth h' e i) :
    (h'.team i).Map (R.taxi (S.throttle q.m)) (pi.lift fun _ => h'.toward i) where
  arr := pi.lift fun _ => T.F.arr
  src z := funext fun _ => T.F.src z
  tgt z := funext fun _ => T.F.tgt z
  comp z w g := funext fun _ => T.F.comp z w g

variable [Subsingleton R.I]

def roadway (T : h.Teeth h' e i) : (h'.team i).Map (S.curb h.fits) (h.record h' e i) :=
  (((S.steer q.m).liftComb _ T.parade (fun z => T.fly_trim z)).lift
    (h.record h' e i ≫ S.bridge h.fits) rfl).lift _ rfl

omit [Subsingleton R.I] in
lemma same_way {u v : (S.curb h.fits).arr A}
    (l : u.left = v.left) (r : u.right = v.right)
    (w : (S.wire h.fits).arr.app u = (S.wire h.fits).arr.app v) : u = v := by
  apply GD.Restrict.Arrow.ext l r
  exact S.street_ext (by rw [u.edge.src,v.edge.src,l]) w

lemma match_way (z : (h'.ppAct i).gd.arr A) :
    T.roadway.arr.app ((h'.teamwork i).arr.app z) =
      (S.widen h.fits).arr.app ((S.forgetMap (l_le e)).arr.app z.1.1) := by
  apply same_way (h:=h)
  · exact (T.roadway.src _).trans (( ((h'.ppAct i).map.trans (S.forgetMap (l_le e))).trans
      (S.widen h.fits)).src z).symm
  · exact (T.roadway.tgt _).trans (( ((h'.ppAct i).map.trans (S.forgetMap (l_le e))).trans
      (S.widen h.fits)).tgt z).symm
  · funext k
    rw [Subsingleton.elim k i]
    exact T.match_turn z

end Teeth

lemma pp_flies {u : (S.gd q.l).arr A} {x y : h.piece i A}
    (d : (S.gd q.l).Edge u x.1.2 y.1.2)
    (s : (h.sideAct i).Flies ((h.chime i).arr.app u) x.1.1 y.1.1) :
    (h.ppAct i).Flies u x y := by
  let P := h.ppAct i
  have f : P.Flies u x (P.act u x d.src) := .mk _
  have t := (f.push (h.ppAct_side i)).unique s
  exact (show P.act u x d.src = y from Subtype.ext (Prod.ext t
    (f.edge.tgt.symm.trans d.tgt))) ▸ f

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid
