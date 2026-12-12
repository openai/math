module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTray
public import OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveCoeff
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.DiagramPairing

/-! Compatibility of arithmetic and generic U with cup products and base change. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TrayCoeffs.Arrow

variable {I J : Type*} [Category* I] [Category* J]
variable {S T U V : Sites J} {W : Sites I}
    {A : TrayCoeffs S} {B : TrayCoeffs T} {C : TrayCoeffs U}
    {D : TrayCoeffs V} {P : TrayCoeffs W}

/-- Underlying arrow of complexes (typed along a functor). -/
abbrev cxOver (F : J ⥤ I) (u : A.Arrow (P.reindex F)) :
    A.cdga.cx.Arrow (P.cdga.cx.pre F) :=
  u.cdga.cx

lemma cxOver_cup (F : J ⥤ I) (u : A.Arrow (P.reindex F)) :
    A.cdga.cup.MapsArrow (P.cdga.cup.whisker F)
      (cxOver F u) (cxOver F u) (cxOver F u) :=
  u.cdga.cup

lemma cx_square {u : A.Arrow B} {v : B.Arrow D} {w : A.Arrow C} {x : C.Arrow D}
    (h : v.comp u = x.comp w) :
    v.cdga.cx.comp u.cdga.cx = x.cdga.cx.comp w.cdga.cx :=
  congrArg (fun a => a.cdga.cx) h

end OAI.NumberTheory.Transcendence.TrayCoeffs.Arrow

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local Weave

variable (p : ℕ) [Fact p.Prime]

abbrev Ac : Coef (valSites.pre (arith p)) :=
  fun L => (A p L).cdga.cx

abbrev Rc : Coef (valSites.pre (gen p)) :=
  fun L => (R p L).cdga.cx

abbrev Sc : Coef (LogFam.sites (SnPair.log (Sp (Qpbar p)))) :=
  fun L => (S p L).cdga.cx

abbrev aA : CAction bc (Ac p) where
  res h g := (moveA h g).arrow.cxOver (bc g)
  cup L := (A p L).cdga.cup

abbrev aR : CAction bc (Rc p) where
  res h g := (moveR h g).arrow.cxOver (bc g)
  cup L := (R p L).cdga.cup

abbrev aS : CAction snBC (Sc p) where
  res h g := (moveS h g).arrow.cxOver (snBC g)
  cup L := (S p L).cdga.cup

abbrev locC : (Ac p).Map (Rc p) :=
  fun L => (loc p L).arrow.cdga.cx

abbrev snC : (Sc p).Map (Rc p).restrict :=
  fun L => (sn p L).arrow.cxOver (openF p)

lemma locC_maps : CMaps (aA p) (aR p) (locC p) where
  res h g := TrayCoeffs.Arrow.cx_square (loc_move h g)
  cup L := (loc p L).arrow.cdga.cup

lemma snC_maps : CMaps (aS p) (aR p).restrict (snC p) where
  res h g := TrayCoeffs.Arrow.cx_square (sn_move h g)
  cup L := (sn p L).arrow.cxOver_cup _

abbrev ASeries := (Ac p).rg
abbrev RSeries := (Rc p).rg
abbrev SSeries := (Sc p).rg

abbrev aAct := (aA p).rg
abbrev rAct := (aR p).rg
abbrev sAct := (aS p).rg

abbrev locSeries := (locC p).rg
abbrev snSeries := (snC p).rgRestrict

lemma loc_preserves : Preserves (aAct p) (rAct p) (locSeries p) :=
  (locC_maps p).preserves

lemma sn_preserves : Preserves (sAct p) (rAct p).restrict (snSeries p) :=
  (snC_maps p).preserves_restrict

end OAI.NumberTheory.Transcendence.Deep.Period
