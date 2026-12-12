module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange

/-!
Compatibility with model evaluation: version for smooth projective
diagrams.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep
open Arith.Local LogFam Geo

namespace Period

variable {p : ℕ} [Fact p.Prime]
  {J : Type*} [Category* J]
  (Z : J ⥤ SchFT (Qpbar p)) (Y : Cell J) (i : ℤ)

attribute [local irreducible] CxSh.Arrow.rg CxSh.god Coeffs.Arrow.hcell

def openView :
    (coeffs (openUnits Z)).hcell Y i ≃+
      Piece.H Z Y i (N (Qpbar p)) :=
  Piece.view Z Y i (coeffs (ofSFT (Sp (Qpbar p))))

/-- The map of cohomology on the diagram to the de Rham group. -/
def openClass :
    (coeffs (openUnits Z)).hcell Y i →+ (Y.map Z).HD i :=
  ((Y.map Z).fromN i).toAddMonoidHom.comp
    ((Piece.pin Z Y i _).symm.toAddMonoidHom.comp
      (openView Z Y i).toAddMonoidHom)

open Piece Deligne

lemma openClass_apply (x) :
    openClass Z Y i x =
      (Y.map Z).fromN i ((pin Z Y i (N (Qpbar p))).symm (openView Z Y i x)) :=
  rfl

lemma pin_openClass (x) :
    pin Z Y i (dR (Qpbar p)) (openClass Z Y i x) =
      map Z Y i (dRunit (Qpbar p)) (openView Z Y i x) := by
  rw [openClass_apply, Cell.fromN_apply, ← map_pin, AddEquiv.apply_symm_apply]

variable (X : J ⥤ SNC (Qpbar p))

lemma pin_snClass (x) :
    pin (X ⋙ openF p) Y i (dR (Qpbar p)) (snClass X Y i x) =
      map X Y i (LogToD (Qpbar p)) (snView X Y i x) :=
  pin_record ..

abbrev snJ : openUnits (X ⋙ openF p) ⟶ X ⋙ snF p :=
  Functor.whiskerLeft X (SnPair.logJNat _)

set_option maxHeartbeats 1200000 in
lemma openView_snJ (x) :
    openView (X ⋙ openF p) Y i ((DMap.ofHom (snJ X)).coeffArrow.hcell Y i x) =
      map X Y i (LogOpen (Qpbar p)) (snView X Y i x) :=
  view_over X Y i (openF p) (Q := coeffs (ofSFT _))
    (DMap.ofHom (SnPair.logJNat _)).coeffArrow x

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space

lemma snClass_open (x) :
    openClass (X ⋙ openF p) Y i ((DMap.ofHom (snJ X)).coeffArrow.hcell Y i x) =
      snClass X Y i x := by
  apply (pin _ Y i (dR (Qpbar p))).injective
  rw [pin_openClass, pin_snClass, openView_snJ, LogToD, map_comp]
  rfl

lemma hcell_split {S : LogSch} {F G : J ⥤ LogFam S}
    (η : F ⟶ G) (ε : G ⟶ F) (e : η ≫ ε = 𝟙 _) (x) :
    (DMap.ofHom η).coeffArrow.hcell Y i ((DMap.ofHom ε).coeffArrow.hcell Y i x) = x := by
  have h : (DMap.ofHom η).coeffArrow.comp (DMap.ofHom ε).coeffArrow =
      .id _ := by
    rw [← DMap.coeffArrow_comp, ← DMap.coeffArrow_id]
    exact DMap.coeffArrow_congr _ _ fun j => congrArg (fun u => ((DMap.ofHom u).app j).hom) e
  rw [← AddMonoidHom.comp_apply, ← Coeffs.Arrow.hcell_comp, h, Coeffs.Arrow.hcell_id]; rfl

variable (hs : ∀ j, Smooth (Z.obj j).π) (hp : ∀ j, IsProjective (Z.obj j).π)

@[implicit_reducible]
def projective (hs : ∀ j, Smooth (Z.obj j).π) (hp : ∀ j, IsProjective (Z.obj j).π) :
    J ⥤ SNC (Qpbar p) where
  obj j := SnPair.compact (Z.obj j)
  map f := SnPair.compactMap (Z.map f)
  map_id j := SnPair.Hom.ext (Z.map_id j)
  map_comp f g := SnPair.Hom.ext (Z.map_comp f g)

abbrev forgetProjective : projective Z hs hp ⋙ snF p ⟶ openUnits Z :=
  Functor.whiskerLeft (projective Z hs hp) (SnPair.logForgetNat _)

lemma split_projective :
    snJ (projective Z hs hp) ≫ forgetProjective Z hs hp = (𝟙 (openUnits Z)) :=
  NatTrans.ext (funext fun j =>
    ((projective Z hs hp).obj j).logJ_logForget.trans ((ofSFT _).map_id _))

lemma projective_open (x) :
    snClass (projective Z hs hp) Y i ((DMap.ofHom (forgetProjective Z hs hp)).coeffArrow.hcell Y i x)
      = openClass Z Y i x :=
  (snClass_open Y i (projective Z hs hp) _).symm.trans
    (congrArg (openClass Z Y i) (hcell_split Y i _ _ (split_projective Z hs hp) x))

end Period

open Period

lemma PP.ticket (pp : PP) [pp.Model]
    {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J]
    {Z : J ⥤ SchFT (Qpbar p)} {Y : Cell J} {i : ℤ} {M : J ⥤ LogSch}
    {B : Type} [CommRing B] {c : LogSch.DChart (Prelog.units B).bundle M} {α : B →+* W p}
    {m : total (openUnits Z) ⟶ M} {l : LogCenters (Z ⋙ arith p) .small M}
    (hs : ∀ j, Smooth (Z.obj j).π) (hp : ∀ j, IsProjective (Z.obj j).π)
    (sq : ∀ j, (m.app j).hom = l.inc j) {hm : OverModel c α m} (hl : OverCenter c α l)
    {L : ℕ} {x} {y} (r : hm.Agrees (permits_units Z) L x y) :
    Ticket pp L hl (openClass Z Y i x) y := by
  rw [← projective_open Z Y i hs hp]
  refine Model.sn (X := projective Z hs hp) (l := l) ?_ hl
    (r.pre (permits_sn (projective Z hs hp)) (forgetProjective Z hs hp))
  intro j
  change 𝟙 _ ≫ 𝟙 _ ≫ (m.app j).hom = l.inc j
  rw [Category.id_comp, Category.id_comp, sq]

end OAI.NumberTheory.Transcendence.Deep
