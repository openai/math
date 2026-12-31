module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasGear
public import OAI.NumberTheory.Langlands.LatticeModifications.Actor
public import OAI.NumberTheory.Langlands.LatticeModifications.Root

/-! # Common branch over a gear -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uGear

open Langlands
open Langlands.AG Space uBranch

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (σ : E ≃ E)
  (A u v B : List (Step n E)) (a : ℕ) (t l : ℕ∞)

def wheel :=
  pb (pieceProject p k σ (A ++ (u ++ B)) a t l) (fst _ _ _ _ u v _ _)

def seat : wheel p k σ A u v B a t l ⟶ uGear p k σ A u v B l :=
  pb.snd ..

def rim : wheel p k σ A u v B a t l ⟶ piece p k σ (A ++ (u ++ B)) a t l :=
  pb.fst ..

omit [Finite E] in
lemma rim_pb :
    IsPullback (rim p k σ A u v B a t l) (seat ..) (pieceProject ..) (fst ..) :=
  pb.isPullback ..

variable {A u v B a t l}
  (r : MarkRange (A ++ (u ++ B)) a t l) (r' : MarkRange (A ++ (v ++ B)) a t l)


variable (v) in
lemma wheel_pb :
    IsPullback (rim p k σ A u v B a t l ≫ root p k σ r) (seat ..)
      (oak.clutch ..) (snd .. ≫ returnLeg.clutch ..) :=
  (rim_pb ..).paste_horiz (root_pb ..)

def spoke : wheel p k σ A u v B a t l ⟶ piece p k σ (A ++ (v ++ B)) a t l :=
  (root_pb p k σ r').lift (rim .. ≫ root p k σ r)
    (seat .. ≫ snd ..) (by rw [Category.assoc (seat ..)]; exact (wheel_pb ..).w)

@[reassoc] lemma spoke_root :
    spoke p k σ r r' ≫ root p k σ r' = rim .. ≫ root p k σ r :=
  (root_pb ..).lift_fst ..

@[reassoc] lemma spoke_tagKey :
    spoke p k σ r r' ≫ tagKey .. = rim .. ≫ tagKey .. := by
  rw [← root_key p k σ r',spoke_root_assoc,root_key]

lemma spoke_pb :
    IsPullback (spoke p k σ r r') (seat ..) (pieceProject ..) (snd ..) :=
  .of_right (by rw [spoke_root]; exact wheel_pb ..) ((root_pb ..).lift_snd ..) (root_pb ..)

variable {m : ℕ∞}
    (h : uAtlas.Room (A ++ (u ++ B)) l m)
    (h' : uAtlas.Room (A ++ (v ++ B)) l m)

omit [Finite E] in
lemma rim_link {R : CommAlgCat.{0} k} (x : wheel p k σ A u v B a t l R)
    {L} (e : L = (seat .. ≫ base ..).app x) :
    L = (pieceProject .. ≫ returnLeg.base ..).app x.val.1 := by
  rw [e,comp_app,comp_app,x.2]
  rfl

open isoJet (gd castAfter)

set_option backward.isDefEq.respectTransparency.types false in
def drive : (gd p k n E m).Action (seat p k σ A u v B a t l ≫ base ..) where
  act j x e :=
    ⟨((pieceAction p k σ r h).act j x.val.1 (rim_link p k σ x e),
      (action p k σ h h').act j x.val.2 e), by
      rw [(equivariant_piece ..).act,(equivariant_fst ..).act]
      exact GD.Action.act_congr _ rfl x.property⟩
  app_act _ _ _ := (action p k σ h h').app_act ..
  act_map φ j x e := Subtype.ext <| Prod.ext
    ((pieceAction p k σ r h).act_map φ j x.val.1 (rim_link p k σ x e))
    ((action p k σ h h').act_map φ j x.val.2 e)
  act_id j x e := Subtype.ext <| Prod.ext
    ((pieceAction p k σ r h).act_id j x.val.1 (rim_link p k σ x e))
    ((action p k σ h h').act_id j x.val.2 e)
  act_comp j i x _ e := Subtype.ext <| Prod.ext
    ((pieceAction p k σ r h).act_comp j i x.val.1 _ (rim_link p k σ x e))
    ((action p k σ h h').act_comp j i x.val.2 _ e)

lemma equivariant_seat :
    (drive p k σ r h h').Equivariant (action p k σ h h') (GD.refl _) (seat ..) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

lemma equivariant_rim :
    (drive p k σ r h h').Equivariant (pieceAction p k σ r h) (GD.refl _) (rim ..) :=
  ⟨fun x => (rim_link p k σ x rfl).symm,fun _ _ _ => rfl⟩

variable {p k σ} {R : CommAlgCat.{0} k}

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.uBranch.piece_ext
    {w : List (Step n E)} (rw : MarkRange w a t l) {x y : piece p k σ w a t l R}
    (he : (pieceProject ..).app x = (pieceProject ..).app y)
    (hk : (tagKey ..).app x = (tagKey ..).app y) : x = y := by
  refine (root_pb p k σ rw).app_ext (Subtype.ext (Prod.ext ?_ hk)) he
  exact congrArg (·.clutch) he

private lemma cast_congr {x y : isoJet p k n E t R} {j : isoJet p k n E m R}
    (he : x = y) {h₁ h₂} : castAfter x j h₁ = castAfter y j h₂ := by subst y; rfl

private lemma tag_prop (j : isoJet p k n E m R)
    (x : piece p k σ (A ++ (u ++ B)) a t l R)
    (y : piece p k σ (A ++ (v ++ B)) a t l R)
    (hk : (tagKey ..).app x = (tagKey ..).app y)
    {e e'} :
    (tagKey ..).app ((pieceAction p k σ r h).act j x e) =
      (tagKey ..).app ((pieceAction p k σ r' h').act j y e') :=
  cast_congr (j := j) hk

variable (p k σ)
lemma equivariant_spoke :
    (drive p k σ r h h').Equivariant (pieceAction p k σ r' h')
      (GD.refl _) (spoke p k σ r r') where
  over x := by
    rw [comp_app (pieceProject ..),← comp_app (spoke ..), (spoke_pb ..).w]
    rfl
  act j x e := by
    apply piece_ext r'
    · rw [(equivariant_piece ..).act]
      conv =>
        lhs
        rw [← comp_app,(spoke_pb ..).w,comp_app,(equivariant_seat ..).act,(equivariant_snd ..).act]
      exact GD.Action.act_congr _ rfl (congrArg (·.app x) (spoke_pb p k σ r r').w.symm)
    · rw [← comp_app (spoke ..), spoke_tagKey, comp_app,(equivariant_rim ..).act]
      exact tag_prop r r' h h' _ _ _ (congrArg (·.app x) (spoke_tagKey ..).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.uGear
