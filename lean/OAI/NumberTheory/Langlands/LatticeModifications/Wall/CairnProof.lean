module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Teeth
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Boulevard

/-!
Teeth give cairns.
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

abbrev elbow (q q' : Eon) : Eon := ⟨q.t,q.l,q'.l⟩

structure Bend (h : q.Valid S a) (h' : q'.Valid S a) : Prop where
  mid : (elbow q q').Valid S a
  lft : q ≤ elbow q q'
  rgt : elbow q q' ≤ q'

namespace Bend
variable {h h'} [Subsingleton R.I] [S.Tidy]
variable (b : h.Bend h')

abbrev road (T : b.mid.Teeth h' b.rgt i) := T.roadway.trans (S.key b.mid.fits)

lemma road_chime (T : b.mid.Teeth h' b.rgt i) (z : (h'.team i).arr A) :
    (h.chime i).arr.app ((b.road i T).arr.app z) =
      (isoJet.lower (S.throttle_mono (m_le b.lft))).app (T.F.arr.app z) := by
  exact congrArg (fun f => (S.horn _).app (f.app (T.roadway.arr.app z)) i)
    (Shape.key_bridge b.mid.fits h.fits)

lemma pass_side (T : b.mid.Teeth h' b.rgt i) (z : (h'.team i).arr A) :
    (h.sideAct i).Flies ((h.chime i).arr.app ((b.road i T).arr.app z))
      ((h.lower h' e i).app z.left).1.1 ((h.lower h' e i).app z.right).1.1 := by
  rw [road_chime, ← h.lower_lower b.mid b.lft i h' b.rgt]
  exact (T.fly z).push (uBranch.equivariant_lower (b.mid.safe i)
    marked.mapsBounded_piece (S.room _ i) (h.safe i) (S.room _ i)
    (t_le b.lft) (m_le b.lft) (S.throttle_mono (m_le b.lft)))

def pass (T : b.mid.Teeth h' b.rgt i) : (h'.team i).Map (h.ppAct i).gd (h.lower h' e i) :=
  (h.ppAct i).liftComb _ (b.road i T) fun z => h.pp_flies i (by
    rw [← h.lower_lower b.mid b.lft i h' b.rgt]
    exact ⟨(b.road i T).src z, (b.road i T).tgt z⟩) (b.pass_side e i T z)

lemma pass_match (T : b.mid.Teeth h' b.rgt i) :
    (h'.teamwork i).arr ≫ (b.pass e i T).arr = (h.lowerMap h' e i).arr := by
  ext A z : 2
  refine Subtype.ext (Prod.ext ?_ rfl)
  refine (congrArg (S.key b.mid.fits).arr.app (T.match_way z)).trans
    ((congrArg (·.app ((S.forgetMap (l_le b.rgt)).arr.app z.1.1)) (Shape.widen_key b.mid.fits)).trans ?_)
  exact Reframe.Arrow.ext
    (Shape.forget_forget z.1.1.src (l_le b.rgt) b.mid.fits.le)
    (Actor.lower_lower z.1.1.actor (l_le b.rgt) b.mid.fits.le)

def cairn (T : b.mid.Teeth h' b.rgt i) (g : ZarSurj (h'.assigned i)) : h.Cairn h' e i where
  r := ⟨_,_,_,g.fpqc,b.pass e i T⟩
  zar := g
  section_eq := h.lower_assigned h' e i
  lift := 𝟙 _
  src := rfl
  tgt := rfl
  arr := b.pass_match e i T

end Bend

open uBranch

variable [Subsingleton R.I] [S.Boulevard]

abbrev corner (_h : q.Valid S a) (i : R.I) :=
  uBranch.piece R.p R.k R.σ (S.profile i).word a q.t q.m

lemma assigned_based (d : h.corner i A) (hd : (origin ..).app d = latSpace.std R.p R.n R.E A)
    (y : S.auxiliary A) :
    (Subsp.range (h.assigned i)).LocalMem (d.1.2,y) := by
  let x : S.uTrim q.m A :=
    (fun j => (Subsingleton.elim i j) ▸ (project ..).app d,y)
  have xi : x.1 i = (project ..).app d := rfl
  let w : S.trim q.m A := ⟨(x,()),by
    funext k
    rw [Subsingleton.elim k i]
    exact hd⟩
  apply (S.bridge_zar h.fits w).mono
  rintro B φ ⟨z,hz⟩
  have e : (S.run h.fits).app z = (S.uTrim _).map φ x :=
    congrArg (S.seat _).app hz
  have u := congrArg Prod.snd e
  refine ⟨⟨((h.corner i).map φ d, z),?_⟩,Prod.ext rfl u⟩
  exact ((project ..).naturality φ d).trans ((congrArg (·.1 i) e).symm)

lemma assigned_zar : ZarSurj (h.assigned i) := by
  rintro A ⟨x,y⟩
  let d : h.corner i A := (taut q.t q.m (S.coreSub a i).ι).app x
  apply (isoJet.ends_zarSurj (l:=S.throttle q.m)
    ((origin ..).app d, latSpace.std R.p R.n R.E A)).bind
  rintro B φ ⟨j,hj⟩
  have l : (R.turn _).src.app j = (origin ..).app ((h.corner i).map φ d) :=
    (congrArg Prod.fst hj).trans ((origin ..).naturality φ d).symm
  let d' := (h.sideAct i).act j _ l
  have hd : (origin ..).app d' = latSpace.std R.p R.n R.E B :=
    ((h.sideAct i).app_act ..).trans ((congrArg Prod.snd hj).trans (latSpace.map_std φ))
  exact (h.assigned_based i d' hd (S.auxiliary.map φ y)).mono (fun ψ r => by
    erw [Space.map_comp]; exact r)

end Eon.Valid

lemma Shape.cairnLaw {R : Roster} (S : Shape R) [S.Tidy] [S.Boulevard] : S.CairnLaw where
  reach _ {a q} h i := by
    refine ⟨q.l + S.buffer + a + a, ?_⟩
    intro q' h' e g
    have hm : (q.l : ℕ∞) ≤ q'.m :=
      le_trans (by exact_mod_cast show q.l ≤ q'.t by omega) (h'.safe i).le
    have m := S.throttle_mono hm
    let b : h.Bend h' := ⟨
      ⟨⟨by exact_mod_cast NeZero.pos q.l, m.trans h'.fits.2⟩,
        fun j => (h.safe j).increase h.fits.le⟩,
      ⟨le_rfl, by exact_mod_cast h.fits.le,e.l⟩,
      ⟨e.t, by exact_mod_cast hm,le_rfl⟩⟩
    obtain ⟨T⟩ := b.mid.teeth h' b.rgt i (by unfold Shape.throttle; exact_mod_cast g)
    exact ⟨b.cairn e i T (h'.assigned_zar i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
