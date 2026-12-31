module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.EditLaw

/-!
Extend the page to the jet digit chart.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape.Window
open Ground Profile
variable {R : Roster} {S : Shape R} (x : S.FullMat (baseAlg R.k)) (i : R.I) (m : ℕ)

abbrev east (S : Shape R) (i : R.I) : S.plainSlot i ⟶ latSpace R.p R.k R.n R.E :=
  pb.fst .. ≫ pb.fst .. ≫ chain.tgt ..

abbrev post (S : Shape R) (i : R.I) (m : ℕ) : S.citySlot m i ⟶ isoJet R.p R.k R.n R.E m :=
  pb.fst .. ≫ returnLeg.clutch ..

abbrev west (S : Shape R) (i : R.I) : S.plainSlot i ⟶ latSpace R.p R.k R.n R.E :=
  pb.fst .. ≫ pb.snd ..

abbrev border (S : Shape R) (i : R.I) :=
  prod.lift (west S i) (east S i)

lemma border_pb :
    IsPullback (post S i m) (S.leaveSlot m i) (isoJet.ends ..) (border S i) := by
  have h := (S.leaveSlot_pb m i).paste_horiz (returnLeg.isPullback_drop ..)

  exact h

abbrev shell := isoBundle m (page x i m ≫ west S i) (page x i m ≫ east S i)

abbrev ornament := spread i S ≫ city x i m ≫ post S i m

lemma ornament_ends : ornament x i m ≫ isoJet.ends .. = page x i m ≫ border S i :=
  congrArg ((spread i S ≫ city x i m) ≫ ·) (border_pb i m).w

lemma west_std : west S i = toPt _ ≫ latSpace.stdHom .. :=
  pb.condition ..

def tool : isoBundle.Pen m (page x i m ≫ west S i) (page x i m ≫ east S i) where
  a := page x i m ≫ west S i ≫ isoJet.refl ..
  b := ornament x i m
  a_src := by ext A y; exact (R.turn m).src_id _
  a_tgt := by rw [west_std]; ext A y; exact (R.turn m).tgt_id _
  b_src := by
    have : ornament x i m ≫ isoJet.src .. = page x i m ≫ west S i :=
      congrArg (· ≫ prod.fst) (ornament_ends x i m)
    rw [this, west_std]
    rfl
  b_tgt := congrArg (· ≫ prod.snd) (ornament_ends x i m)

lemma shell_pb :
    IsPullback (isoBundle.jet .. : shell x i m ⟶ _) (isoBundle.base ..)
      (isoJet.ends ..) (page x i m ≫ border S i) := isoBundle.isPullback ..

def duct : shell x i m ⟶ S.citySlot m i :=
  (border_pb i m).lift _ (isoBundle.base .. ≫ page x i m)
    ((shell_pb x i m).w.trans (Category.assoc ..).symm)

lemma duct_post : duct x i m ≫ post S i m = isoBundle.jet .. :=
  IsPullback.lift_fst ..

lemma duct_pb : IsPullback (duct x i m) (isoBundle.base ..) (S.leaveSlot m i) (page x i m) := by
  refine IsPullback.of_right ?_ (IsPullback.lift_snd ..) (border_pb i m)
  rw [duct_post]
  exact shell_pb ..

abbrev pane := (tool x i m).chart ≫ duct x i m

lemma pane_post :
    pane x i m ≫ post S i m = (tool x i m).chart ≫ isoBundle.jet .. := by
  rw [pane, Category.assoc, duct_post]

lemma pane_leave : pane x i m ≫ S.leaveSlot m i = prod.fst ≫ page x i m := by
  rw [pane, Category.assoc, (duct_pb ..).w, isoBundle.Pen.chart_base_assoc]

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [FlatBasic R.k] [R.Basis]
variable [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
    [PanelSliceLaw R.p R.k R.n R.E]
variable [JetOrientation R.p R.k R.n R.E] [JetOrientationLaws R.p R.k R.n R.E]
    [JetDigitIso R.p R.k R.n R.E] [JetDigitLaw R.p R.k R.n R.E]

lemma pane_canvas :
    Canvas (S.cityOrient m i) (boxOp (prod.isPullback ..) (R.meadowOp _) (teich.orient ..))
      (pane x i m) := by
  have hc := page_canvas x i m
  have j := (JetOrientationLaws.strong (p:=R.p) (k:=R.k) (n:=R.n) (E:=R.E) m).rep
  have ch := (chain.src_proper R.p R.k (S.profile i).word).rep.base
    (pb.isPullback _ (latSpace.F _ _ _ 1 R.σ))
  have d := j.base (returnLeg.isPullback_drop (S.profile i).word m (latSpace.F _ _ _ 1 R.σ)
      (𝟙 _))
  have spl : S.cityOrient m i = (S.plainOrient i).chain ((isoJet.orient ..).base
      (border_pb i m)) := by
    unfold cityOrient retOrient returnLeg.orient returnLeg.orientDrop
    refine (Op.thenAs_base _ _ ch d (pb.isPullback _ (latSpace.stdHom ..))
      (S.leaveSlot_pb m i) rfl (pb.isPullback ..)).trans ?_
    exact congrArg (fun u => (S.plainOrient i).chain u) (Op.base_base (isoJet.orient ..)
      (returnLeg.isPullback_drop ..) (S.leaveSlot_pb m i))
  rw [spl]
  have c := hc.base ((isoJet.orient ..).base (border_pb i m))
    (j.base (border_pb i m)) (duct_pb x i m)
  apply c.comp
  have change_base {f} {t} (pb : IsPullback f (isoBundle.base ..) (isoJet.ends ..) t)
      (e₁ : f = (isoBundle.jet .. : shell x i m ⟶ _))
      (e₂ : t = page x i m ≫ border S i) :
      (isoJet.orient ..).base pb = (isoJet.orient ..).base (shell_pb x i m) := by
    subst f; subst t; rfl
  rw [Op.base_base, change_base _ (duct_post x i m) rfl]
  have := JetDigitIso.isIso (tool x i m)
  have t := Canvas.push (R.meadowOp _) hc.rep' ((isoJet.orient ..).base (shell_pb x i m))
    (j.base (shell_pb x i m)) (.of_isIso _) (tool x i m).chart_base
  have e := JetDigitLaw.orient (tool x i m)
  change _ = (isoJet.orient ..).base (shell_pb x i m) at e
  have g := Op.post_thenEquiv (j.base (shell_pb x i m)) (BEquiv.iso _)
    ((teich.orient ..).base (prod.isPullback ..).flip) (tool x i m).chart_base
  rw [e, ← flatOp_iso] at g
  rw [g] at t
  exact t

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Window
