module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat
public import OAI.NumberTheory.Langlands.AG.EStamp
import OAI.NumberTheory.Langlands.AG.Trivial
import OAI.NumberTheory.Langlands.AG.EQC.Dual

/-! # Invariance of the residual section on restricted bill sources -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat
open _root_.CategoryTheory AG Space Tiny

section

variable {k : Type} [Field k] {W X Y Z : Space k} {G : GD X} {H : GD Y}
  (M : EQC G)

/-- Canonical pullback move. -/
def rotation (N : EQC H) :=
  moveIso N (𝟙 H.arr) H.src H.tgt (fun _ => ⟨rfl,rfl⟩)

lemma invariant_of_rotation (N : EQC H) (s : N.val.Sec)
    (e : (s.pull H.src).map (rotation N).hom = s.pull H.tgt) :
    N.InvariantSec s := by
  rintro A _ _ a ⟨rfl,rfl⟩
  exact congrArg (fun s => QC.Sec.eval s a) e

def ascend (v : Z ⟶ W) {a : W ⟶ G.arr} {p q : W ⟶ X}
    (e : ∀ {A} (x : W A), G.Edge (a.app x) (p.app x) (q.app x))
    {r s : Z ⟶ X} (hp : r = v ≫ p) (hq : s = v ≫ q) :=
  QC.pullEq hp M.val ≪≫ (QC.pull v).mapIso (moveIso M a p q e) ≪≫ QC.pullEq hq.symm M.val
lemma ascend_eq (v : Z ⟶ W) {a : W ⟶ G.arr} {p q : W ⟶ X}
    (e : ∀ {A} (x : W A), G.Edge (a.app x) (p.app x) (q.app x))
    {r s : Z ⟶ X} (hp : r = v ≫ p) (hq : s = v ≫ q)
    {b : Z ⟶ G.arr} (w : v ≫ a = b)
    (i : ∀ {A} (x : Z A), G.Edge (b.app x) (r.app x) (s.app x)) :
    ascend M v e hp hq = moveIso M b r s i := by
  subst b r s
  exact Iso.ext (QC.hom_ext fun _ _ _ => rfl)

lemma rotator {g : Y ⟶ X} (F : GD.Map H G g) {v : H.arr ⟶ W}
    {a : W ⟶ G.arr} {p q : W ⟶ X}
    (e : ∀ {A} (x : W A), G.Edge (a.app x) (p.app x) (q.app x))
    (hp : H.src ≫ g = v ≫ p) (hq : H.tgt ≫ g = v ≫ q)
    (w : v ≫ a = F.arr) :
    ascend M v e hp hq = rotation ((EQC.pull F).obj M) := by
  refine (ascend_eq M v e hp hq w (fun x => ⟨F.src x,F.tgt x⟩)).trans ?_
  exact Iso.ext (QC.hom_ext fun _ _ _ => rfl)

lemma tensor_rotation (P Q : EQC H) :
    QC.tensorIso (rotation P) (rotation Q) = rotation (P.tensor Q) :=
  Iso.ext (QC.hom_ext fun _ _ _ => rfl)
end

variable {R : Roster} {S : Shape R} {O P : Layer S} {X : Farm O} {Y : Farm P}
  {s : Set X.special.space.Pt}
  {a : X.Accent} {n : Notch (groove X s)}

/-- Test placed over the band. -/
structure Vocal (s : Set X.special.space.Pt) (f : Y.Map X) where
  b : Y.special.gd.Bill
  bands (p : b.src.Pt) : ptMap (b.f ≫ f.special.map) p ∈ s

namespace Vocal

variable {f : Y.Map X} (v : Vocal s f) (h : Hit a s n)

abbrev pt : v.b.src ⟶ Y.space := v.b.f ≫ Y.spIncl

def ins : v.b.src ⟶ (X.special.space.red s).space :=
  (X.special.space.red s).lift (v.b.f ≫ f.special.map) fun x =>
    map_mem_red _ (fun p _ => v.bands p) (v.b.reduced x)

lemma over : v.pt ≫ f.map = v.ins ≫ neck X s := by
  rw [pt,Category.assoc,← f.comm]
  rfl

def frame : v.b.src ⟶ pb f.map (neck X s) := pb.lift v.pt v.ins v.over

def F : GD.Map v.b.groupoid Y.gd v.pt := v.b.map.trans Y.gdSp

def M : GD.Map v.b.groupoid (groove X s) v.ins :=
  (v.b.map.trans f.special.gdMap).lift _ rfl

def chord (n : Notch (groove X s)) (D : EStamp Y.gd) : ELine v.b.groupoid :=
  (n.line.pull v.M).mul (D.L.pull v.F)

def cross : v.b.groupoid.arr ⟶ pb X.gd.src (neck X s) :=
  pb.lift (v.F.trans f.gdMap).arr (v.b.groupoid.src ≫ v.ins) (by
    rw [Category.assoc _ v.ins,← v.over]
    ext; exact (v.F.trans f.gdMap).src _)

lemma equals : v.cross ≫ h.l.u = v.M.arr := by
  have e : v.cross ≫ h.l.u ≫ (X.special.gd.restrictMap _).arr =
      v.M.arr ≫ (X.special.gd.restrictMap _).arr := by
    apply h.returns
    change ((v.b.map.arr ≫ f.special.gdMap.arr) ≫ _) = _
    rw [Category.assoc,f.comm_arr]; rfl
  ext A x
  have inj (b c : GD.Restrict.Arrow X.special.gd (inc X s) A) (e : b.val = c.val) :
      b = c := by
    refine GD.Restrict.Arrow.ext (Subtype.ext ?_) (Subtype.ext ?_) e
    · change (inc X s).app b.left = (inc X s).app c.left
      rw [← b.edge.src,← c.edge.src,e]
    · change (inc X s).app b.right = (inc X s).app c.right
      rw [← b.edge.tgt,← c.edge.tgt,e]
  exact inj _ _ (congrArg (fun r => Space.Hom.app r x) e)

lemma target : v.b.groupoid.tgt ≫ v.ins = v.cross ≫ h.l.g := by
  ext A x
  refine (v.M.tgt x).symm.trans ?_
  rw [← v.equals h]
  exact (h.l.edge (v.cross.app x)).tgt
variable (c : Y.Clear)
  (hd : Dense (h.I.pull (f.gdMap.arr ≫ X.gd.src)).good)
  (D : EStamp Y.gd)

def pair : Pair (h.l.voicing n h.valid) f.map D.stamp (pb.fst f.map (neck X s)) (pb.snd ..) where
  S := Y.gd.arr
  charted := c.chartArr
  u := f.gdMap.arr
  dense := hd
  a := Y.gd.src
  b := Y.gd.tgt
  ah := by ext; exact (f.gdMap.src _).symm
  bh := by ext; exact (f.gdMap.tgt _).symm
  α := rotation D.L.sheaf
  fac := QC.hom_ext fun _ x m => D.e.app_act (a := x) ⟨rfl,rfl⟩ m
  T := v.b.groupoid.arr
  i := v.F.arr
  u' := v.cross
  sq := rfl
  A := v.b.groupoid.src ≫ v.frame
  B := v.b.groupoid.tgt ≫ v.frame
  Aw := by ext; exact (v.F.src _).symm
  Bw := by ext; exact (v.F.tgt _).symm
  AH := rfl
  BH := v.target h

lemma move_pair :
    (v.pair h c hd D).iso () = rotation (v.chord n D).sheaf := by
  refine Eq.trans ?_ (tensor_rotation ((EQC.pull v.M).obj n.line.sheaf)
      ((EQC.pull v.F).obj D.L.sheaf))
  exact congrArg₂ QC.tensorIso
    (rotator _ v.M h.l.edge rfl (v.target h) (v.equals h))
    (rotator _ v.F (v := v.F.arr) (p := Y.gd.src) (q := Y.gd.tgt) (a := 𝟙 _) (fun _ => ⟨rfl,rfl⟩)
      (by ext; exact (v.F.src _).symm) (by ext; exact (v.F.tgt _).symm) rfl)
variable (r : GeneralRatio h.Φ h.j f.map D.stamp
  (pb.fst f.map (neck X s)) (pb.snd ..))

include c hd in
lemma section_inv :
    (v.chord n D).sheaf.InvariantSec ((r.r ()).pull v.frame) := by
  apply invariant_of_rotation
  -- Pair A and B are the two projections followed by frame.
  refine Eq.trans ?_ (r.eq h.edge (v.pair h c hd D) ())
  exact congrArg (fun e : _ ≅ _ => (((r.r ()).pull v.frame).pull v.b.groupoid.src).map e.hom)
    (v.move_pair h c hd D).symm

lemma unity {k : Type} [Field k] {Z : Space k} {G : GD Z} (L : ELine G)
    (s : L.sheaf.val.Sec) (hs : L.sheaf.Inv s) (u : s.zeroSet = ∅) :
    L.cls = 0 := by
  rw [s.zeroSet_eq, Set.compl_empty_iff] at u
  have iso : IsIso hs.hom := by
    have : IsIso ((EQC.forget G).map hs.hom) := QC.Sec.isIso_hom_of_univ (L := L.val) s u
    exact isIso_of_reflects_iso _ (EQC.forget G)
  exact (ELine.cls_eq_iff L (.one G)).mpr ⟨(asIso hs.hom).symm⟩

include c hd in
lemma chord_silent (sat : ∀ p, ptMap v.pt p ∈ r.B.vanishing) :
    (v.chord n D).cls = 0 := by
  refine unity _ _ (v.section_inv h c hd D r) ?_
  change ((r.r ()).pull v.frame).zeroSet = ∅
  rw [QC.Sec.zeroSet_pull]
  exact Set.eq_empty_iff_forall_notMem.mpr fun p => by
    rcases r.cover (ptMap v.frame p) with w|⟨⟨⟩,w⟩
    · rw [← ptMap_comp] at w
      exact (w (sat p)).elim
    exact w

include c hd in
lemma silent {L : EPicR X.special.gd}
    (ln : n.cls = EPicR.pull (X.special.gd.restrictMap _) L)
    (sat : ∀ p, ptMap v.pt p ∈ r.B.vanishing) :
    v.b.eval (EPicR.pull f.special.gdMap L +
      n.rate • EPicR.pull Y.gdSp (EPicR.cls D.L)) = 0 := by
  have e : EPicR.pull v.b.map (EPicR.pull f.special.gdMap L) =
      EPicR.pull v.M n.cls := by
    rw [← EPicR.pull_comp,ln,← EPicR.pull_comp]; rfl
  change v.b.charge (EPicR.pull v.b.map _) = 0
  rw [map_add,e,map_smul,← EPicR.pull_comp, Notch.cls, map_smul, EPicR.pull_cls,EPicR.pull_cls,
    ← smul_add, EPicR.cls, EPicR.cls, ← map_add]
  change v.b.charge (n.rate • RealCoeff.of (v.chord n D).cls) = 0
  rw [v.chord_silent h c hd D r sat,map_zero,smul_zero,map_zero]

end Vocal
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat
