module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPGeom
public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArSn
public import OAI.NumberTheory.Transcendence.Geo.Log.SnPair

/-! Geometry in the comparison, in particular for models. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local LogSch

variable {J : Type*} [Category* J] {B C : Type} [CommRing B] [CommRing C]

abbrev total {S : LogSch} (F : J ⥤ LogFam S) : J ⥤ LogSch :=
  F ⋙ LogFam.forget _

abbrev chart (F : J ⥤ LogFam (units (Sp C))) :
    DChart (Prelog.units C).bundle (total F) :=
  (unitsChart C).fam F

lemma chart_geom (F : J ⥤ LogFam (units (Sp C))) (i : J) :
    ((chart F).app i).geom = (F.obj i).π.hom := by
  erw [chart, PLRingSh.Chart.fam_app, PLRingSh.Chart.geom_pull, unitsChart_geom, Category.comp_id]

section

variable {F : J ⥤ LogFam (units (Sp C))}
  {M : J ⥤ LogSch}
  (c : DChart (Prelog.units B).bundle M)

lemma chart_over (α : B →+* C) (m : total F ⟶ M)
    (h : ∀ i, (m.app i).hom ≫ (c.app i).geom = (F.obj i).π.hom ≫ Sp.map α) :
    c.post (plsMap m) = (chart F).pre (Prelog.unitsMap α).bundle := by
  apply PLRingCoeffs.Chart.ext; funext i
  change (c.app i).pull (m.app i) = ((chart F).app i).pre _
  apply LogSch.fromSp_ext
  rw [PLRingSh.Chart.geom_pre, chart_geom, PLRingSh.Chart.geom_pull, h]

end

section

variable {G : J ⥤ PairScheme} {M : J ⥤ LogSch}

def properCenters (j : G ⋙ Arrow.leftFunc ⋙ unitsFunctor ⟶ M)
    (u : ValBase G B) (f : ∀ i, (M.obj i).X ⟶ Sp B)
    (h : ∀ i, (j.app i).hom ≫ f i = (G.obj i).hom ≫ u.π i)
    (hf : ∀ i, IsProper (f i)) : LogCenters G .small M where
  j i := (j.app i).hom
  comm a := congrArg LogSch.Hom.hom (j.naturality a).symm
  hc i := @HasCenter.ofProper _ _ _ _ _ _ (hf i) _ (h i)
  trivialAt i x := (j.app i).trivialAt (trivialAt_units _ x)

end

variable {p : ℕ} [Fact p.Prime]

abbrev generify (α : B →+* W p) : B →+* Qpbar p :=
  (algebraMap _ _).comp α

abbrev snChart (p : ℕ) [Fact p.Prime] :=
  chart (SnPair.log (Sp (Qpbar p)))

abbrev openF (p : ℕ) [Fact p.Prime] := SnPair.openF (Sp (Qpbar p))

abbrev snCenters (p : ℕ) [Fact p.Prime] :
    LogCenters (openF p ⋙ gen p) .small (total (SnPair.log _)) :=
  ArPair.snCenters _

lemma sn_chart (p : ℕ) [Fact p.Prime] :
    (snChart p).post (snCenters p).pl =
      (baseK p).chart.reindex (openF p) :=
  ArPair.snCenter_chart _ _ fun _ => chart_geom _ _

section
variable {X : J ⥤ SNC (Qpbar p)} {M : J ⥤ LogSch}

/-- The geometric square needed for model evaluation on good pairs. -/
def Square (m : total (X ⋙ SnPair.log _) ⟶ M)
    (l : LogCenters (X ⋙ openF p ⋙ arith p) .small M) : Prop :=
  ∀ i, (X.obj i).j.hom ≫ (m.app i).hom = l.inc i

lemma Square.pl {m : total (X ⋙ SnPair.log _) ⟶ M}
    {l : LogCenters (X ⋙ openF p ⋙ arith p) .small M}
    (h : Square m l) :
    ((snCenters p).pl.reindex X).arrow.comp (plsMap m).arrow =
      (((valPL .small).preMap (specialize p)).reindex (X ⋙ openF p)).arrow.comp l.pl.arrow :=
  ((snCenters p).reindex X).natural_pl l
    (Functor.whiskerLeft (X ⋙ openF p) (specialize p)) m
    (fun i => (h i).trans (Category.id_comp _).symm)

end

section
variable {F : J ⥤ LogFam (units (Sp (Qpbar p)))}
  {M : J ⥤ LogSch} {X : J ⥤ SchFT (Qpbar p)}

/-- The generic fibre diagram maps to the model over Spec B. -/
def OverModel (c : DChart (Prelog.units B).bundle M) (α : B →+* W p)
    (m : total F ⟶ M) : Prop :=
  ∀ i, (m.app i).hom ≫ (c.app i).geom = (F.obj i).π.hom ≫ Sp.map (generify α)

/-- The variety maps to the model over Spec B. -/
def OverCenter (c : DChart (Prelog.units B).bundle M) (α : B →+* W p)
    (l : LogCenters (X ⋙ arith p) .small M) : Prop :=
  ∀ i, l.inc i ≫ (c.app i).geom = (X.obj i).π ≫ Sp.map (generify α)

variable {c : DChart (Prelog.units B).bundle M} {α : B →+* W p}

lemma OverModel.pl {m : total F ⟶ M} (h : OverModel c α m) :
    c.post (plsMap m) = (chart F).pre (Prelog.unitsMap (generify α)).bundle :=
  chart_over c _ m h

lemma baseW_π (α : B →+* W p) (Y : SchFT (Qpbar p)) :
    ((arith p).obj Y).hom ≫ (baseW p).π Y ≫ Sp.map α =
      Y.π ≫ Sp.map (generify α) := by
  change (Y.π ≫ Sp.map (incl p)) ≫ Sp.map (algebraMap _ _) ≫ _ = _
  rw [Category.assoc, ← Category.assoc (Sp.map ..), ← Sp.map_comp]
  rw [generify, IsScalarTower.algebraMap_eq (W p) (O p) (Qpbar p), ← Sp.map_comp]
  rfl

lemma OverCenter.pl {l : LogCenters (X ⋙ arith p) .small M}
    (h : OverCenter c α l) :
    c.post l.pl = ((baseW p).chart.reindex X).pre (Prelog.unitsMap α).bundle :=
  l.natural_chart ((baseW p).reindex X) c α
    fun i => (h i).trans (baseW_π α (X.obj i)).symm

lemma Square.overCenter {Y : J ⥤ SNC (Qpbar p)}
    {m : total (Y ⋙ SnPair.log _) ⟶ M}
    {l : LogCenters (Y ⋙ openF p ⋙ arith p) .small M}
    (h : Square m l) (hm : OverModel c α m) :
    OverCenter (X := Y ⋙ openF p) c α l := by
  intro i
  erw [← h i, Category.assoc, hm i]
  exact (Y.obj i).j.over_assoc _

abbrev openUnits (X : J ⥤ SchFT (Qpbar p)) :=
  X ⋙ LogFam.ofSFT _

/-- Automatic centerings for proper models. -/
abbrev OverModel.centers {j : total (openUnits X) ⟶ M}
    (h : OverModel c α j) (hf : ∀ i, IsProper (c.app i).geom) :
    LogCenters (X ⋙ arith p) .small M :=
  properCenters j (((baseW p).pre α).reindex X) _
    (fun i => (h i).trans (baseW_π α (X.obj i)).symm) hf

lemma OverModel.pre {m : total F ⟶ M} (h : OverModel c α m)
    {E : J ⥤ LogFam (units (Sp (Qpbar p)))} (u : E ⟶ F) :
    OverModel c α (Functor.whiskerRight u (LogFam.forget _) ≫ m) := by
  intro i
  change ((u.app i).hom.hom ≫ (m.app i).hom) ≫ _ = _
  erw [Category.assoc, h i, ← Category.assoc]
  exact congrArg (· ≫ _) (congrArg LogSch.Hom.hom (u.app i).over)

abbrev OverModel.snCenters {Y : J ⥤ SNC (Qpbar p)}
    {m : total (Y ⋙ SnPair.log _) ⟶ M}
    (h : OverModel c α m) (hf : ∀ i, IsProper (c.app i).geom) :
    LogCenters (Y ⋙ openF p ⋙ arith p) .small M :=
  OverModel.centers (X := Y ⋙ openF p)
    (h.pre (Functor.whiskerLeft Y (SnPair.logJNat _))) hf

lemma OverModel.square_snCenters {Y : J ⥤ SNC (Qpbar p)}
    {m : total (Y ⋙ SnPair.log _) ⟶ M}
    (h : OverModel c α m) (hf : ∀ i, IsProper (c.app i).geom) :
    Square m (h.snCenters hf) :=
  fun _ => rfl

end

abbrev snBC (g : GQp p) :=
  SnPair.baseChangeFunctor (Sp.map g.toRingHom)

abbrev snTwist (g : GQp p) :=
  SnPair.logBase (Sp.map g.toRingHom)

lemma sn_twist_sq (g : GQp p) :
    ((snCenters p).pl.reindex (snBC g)).arrow.comp (snTwist g).plsMap.arrow =
      (((valPL .small).preMap (twistK g)).reindex (openF p)).arrow.comp (snCenters p).pl.arrow :=
  ((snCenters p).reindex (snBC g)).natural_pl (snCenters p)
    (Functor.whiskerLeft (openF p) (twistK g)) (snTwist g).total
    (fun X => (X.cart (Sp.map g.toRingHom)).comm.eq)

lemma chart_fam {F : J ⥤ LogFam (units (Sp C))}
    {G : J ⥤ LogFam (units (Sp B))}
    (α : B →+* C) (m : LogFam.DMap F G (unitsMap (Sp.map α))) :
    (chart G).post m.plsMap = (chart F).pre (Prelog.unitsMap α).bundle :=
  chart_over _ _ m.total fun i => by
    rw [chart_geom]
    exact congrArg LogSch.Hom.hom (m.app i).w

lemma sn_twist_chart (g : GQp p) :
    (snChart p).post (snTwist g).plsMap =
      ((snChart p).reindex (snBC g)).pre (Prelog.unitsMap g.toRingHom).bundle :=
  chart_fam _ _

end OAI.NumberTheory.Transcendence.Deep.Period
