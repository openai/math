module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.OmegaApply
public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange

/-!
# U on schemes

We use U in particular on models over an affine base, even singular.
This file collects notation, the map to de Rham cohomology for a family
over the model, and specifies the finiteness and localization facts.
Trivial logs, finite length.

`SchemeU.u M m` is the tray. Use
`attribute [local instance] SchemeU.action`
for scalars via `SchemeU.scal M m`, except with ℤ base because
of the action diamond.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.SchemeU
open LogFam

variable {J : Type} [SmallCategory J]
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {S T : LogSch}

abbrev fam (M : J ⥤ SchFT A) := M ⋙ ofSFT _
abbrev plain (M : J ⥤ SchFT A) := M ⋙ SFT.forget _
abbrev totalLog (X : J ⥤ LogFam S) := X ⋙ forget _
abbrev spaceOf (X : J ⥤ LogFam S) := totalLog X ⋙ LogSch.forget

abbrev familyChart (X : J ⥤ LogFam S) (s : S.X ⟶ Sp B) :=
  (S.fromSp s).fam X

lemma geom_familyChart (X : J ⥤ LogFam S) (s : S.X ⟶ Sp B) (i) :
    ((familyChart X s).app i).geom = (X.obj i).π.hom ≫ s := by
  erw [familyChart, PLRingSh.Chart.fam_app, PLRingSh.Chart.geom_pull, LogSch.fromSp_geom]

abbrev ident (A : Type) [CommRing A] :
    (LogSch.units (Sp A)).X ⟶ Sp A := 𝟙 _

variable (M : J ⥤ SchFT A)

abbrev chart := familyChart (fam M) (ident A)

lemma geom_chart (i) :
    ((chart M).app i).geom = (M.obj i).π :=
  (geom_familyChart _ _ i).trans (Category.comp_id _)

lemma stalk_chart (i x) :
    (((chart M).app i).stalk x).ring = (M.obj i).π.spStalk x := by
  erw [← geom_chart]
  apply RingHom.ext; intro a
  erw [Scheme.Hom.spStalk_apply, PLRingSh.Chart.spCoord_geom]; rfl

variable (m : ℕ)

/-- U at finite length for the diagram of schemes. -/
abbrev u : TrayCoeffs (sites (fam M)) := (chart M).UB m

abbrev scal : (u M m).cdga.ConstMap A :=
  ((chart M).valid_basic.base m).scal

abbrev action : (u M m).cdga.cx.Scalar A := (scal M m).scalar

attribute [local irreducible] TraySh.U TraySh.U.map TraySh.U.base
attribute [local instance] action

lemma level : (u M m).At m := (chart M).valid_basic.level _

lemma bounded (i) : ((u M m).cdga.cx.obj i).Bounded :=
  (level M m i).bounded

lemma unit (i x) (a : A) (h : IsUnit ((M.obj i).π.spStalk x a)) :
    IsUnit ((((scal M m).app i).app x) a).val := by
  apply (((u M m).obj i).stalk x).red_ring_isUnit
  have k := PLRing.Hom.congr_ring
    (PLRingSh.Chart.congr_stalk (PLRingCoeffs.Chart.congr_app
      ((chart M).valid_basic.triangle m) i) x) a
  change ((((chart M).valid_basic.residue m).app i).stalk x).ring
    ((((chart M).app i).stalk x).ring a) = _ at k
  rw [stalk_chart] at k
  exact k ▸ h.map _

/-! ## Families mapping to the model -/

def ReadyBounds (X : J ⥤ LogFam S) (m : ℕ) : Prop :=
  ∀ i, ((forms X).cx.obj i).IsLE (m - 1)

structure Ready (X : J ⥤ LogFam S) (m : ℕ) : Prop where
  cancel (i : J) : (X.obj i).total.IsCancel
  bounds : ReadyBounds X m

def Over (X : J ⥤ LogFam S) (s : S.X ⟶ Sp B) (σ : A →+* B)
    (j : spaceOf X ⟶ plain M) : Prop :=
  ∀ i, j.app i ≫ (M.obj i).π = (X.obj i).π.hom ≫ s ≫ Sp.map σ

variable {M m} {X : J ⥤ LogFam S} {s : S.X ⟶ Sp B} {σ : A →+* B}
    {j : spaceOf X ⟶ plain M}

namespace Ready

variable (r : Ready X m) (s : S.X ⟶ Sp B)

include r in
lemma allows : (diffs X).AllowsBase (familyChart X s) :=
  (S.fromSp s).fam_allows X r.cancel

lemma level : (r.allows s).baseTray.At m :=
  (r.allows s).baseTray_at.mpr r.bounds

abbrev comparison : CDGACoeffs.Hom ((familyChart X s).UB m).cdga (forms X) :=
  ((r.allows s).basicFull (r.level s)).cdga

lemma comparison_scal :
    (((familyChart X s).valid_basic.base m).scal).Maps (constMap X s.spSections)
      (.id B) (r.comparison s).arrow :=
  (r.allows s).basicFull_scal _

end Ready

def toLog (j : spaceOf X ⟶ plain M) : totalLog X ⟶ totalLog (fam M) where
  app i := LogSch.toUnits _ (j.app i)
  naturality _ _ f := LogSch.toUnits_ext (j.naturality f)

namespace Over
variable (h : Over M X s σ j)

include h in
lemma pl :
    (chart M).post (LogSch.plsMap (toLog j)) =
      (familyChart X s).pre (Prelog.unitsMap σ).bundle := by
  apply PLRingCoeffs.Chart.ext; funext i
  change ((chart M).app i).pull ((toLog j).app i) = ((familyChart X s).app i).pre _
  apply LogSch.fromSp_ext
  erw [PLRingSh.Chart.geom_pull, geom_chart, PLRingSh.Chart.geom_pre, geom_familyChart,
      Category.assoc]
  exact h i

abbrev pullU (m : ℕ) :
    TrayCoeffs.Map (LogSch.sitesMap (toLog j)) (u M m) ((familyChart X s).UB m) :=
  (chart M).UBmap (familyChart X s) le_rfl σ _ h.pl

lemma pullU_scal (m : ℕ) :
    (scal M m).Maps ((familyChart X s).valid_basic.base m).scal σ (h.pullU m).cdga.arrow :=
  (chart M).valid_basic.map_scal _ le_rfl _ _ h.pl

variable (r : Ready X m)

abbrev pullD : CDGACoeffs.Map (LogSch.sitesMap (toLog j)) (u M m).cdga (forms X) :=
  (h.pullU m).cdga.post (r.comparison s)

lemma pullD_scal :
    (scal M m).Maps (constMap X s.spSections) σ (h.pullD r).arrow := by
  rw [pullD, CDGACoeffs.Map.post_arrow]
  exact (r.comparison_scal s).comp (h.pullU_scal m)

lemma pullD_act (W : Cell J) (i : ℤ) (a : A) (x : (u M m).hcell W i) :
    (h.pullD r).hcell W i (a • x) =
      (constMap X s.spSections).act (σ a) ((h.pullD r).hcell W i x) :=
  (h.pullD_scal r).hcell_act_map a x

variable {Y : J ⥤ LogFam T} {t : T.X ⟶ Sp C} {τ : A →+* C}
    {k : spaceOf Y ⟶ plain M}

lemma pullD_natural (h' : Over M Y t τ k) (r' : Ready Y m)
    {v : T ⟶ S} (g : DMap Y X v)
    (φ : B →+* C) (e : v.hom ≫ s = t ≫ Sp.map φ) (ec : φ.comp σ = τ)
    (ej : ∀ i, (g.app i).hom.hom ≫ j.app i = k.app i)
    (W : Cell J) (i : ℤ) (x : (u M m).hcell W i) :
    g.formsMap.hcell W i ((h.pullD r).hcell W i x) =
      (h'.pullD r').hcell W i x := by
  have sq : (familyChart X s).post g.plsMap =
      (familyChart Y t).pre (Prelog.unitsMap φ).bundle := by
    apply PLRingSh.Chart.fam_nat
    rw [LogSch.pull_fromSp, LogSch.pre_fromSp, e]
  let a := (familyChart X s).UBmap (familyChart Y t) (le_refl (m : ℕ∞)) φ _ sq
  have sqd : a.cdga.post (r'.comparison t) = g.formsMap.pre (r.comparison s) :=
    congrArg TrayCoeffs.Map.cdga
      ((r.allows s).basicFull_nat (r.level s) (r'.allows t) le_rfl φ g.allows sq (r'.level t)).symm
  rw [pullD, pullD, CDGACoeffs.Map.hcell_post, CDGACoeffs.Map.hcell_post]
  refine (CDGACoeffs.Map.hcell_pre_post sqd ((h.pullU m).hcell W i x)).symm.trans ?_
  refine congrArg (CDGACoeffs.Map.hcell (r'.comparison t) W i) ?_
  change a.hcell _ _ ((h.pullU m).hcell W i x) = (h'.pullU m).hcell W i x
  rw [← TrayCoeffs.Map.hcell_comp_apply]
  apply DFunLike.congr_fun
  apply TrayCoeffs.Map.hcell_congr
  unfold a pullU
  erw [PLRingCoeffs.Chart.comp_UBmap]
  apply PLRingCoeffs.Chart.UBmap_arrow_congr ec
  have elog : g.total ≫ toLog j = toLog k :=
    NatTrans.ext (funext fun i => LogSch.toUnits_ext (ej i))
  rw [PLRingCoeffs.Map.comp_arrow]
  exact (LogSch.plsMap_comp g.total (toLog j)).symm.trans
    (congrArg (fun u => (LogSch.plsMap u).arrow) elog)

end Over

/-! ## Finiteness and localization statements -/

variable {N : J ⥤ SchFT B} (a : SFT.CartNat (Sp.map σ) N M)

lemma overCart : Over M (fam N) (ident B) σ a.toNat := by
  intro i
  change _ = _ ≫ 𝟙 (Sp B) ≫ _
  rw [Category.id_comp]; exact (a.app i).over

abbrev pull (m : ℕ) :
    TrayCoeffs.Map (LogSch.sitesMap (toLog (M := M) (X := fam N) a.toNat))
      (u M m) (u N m) :=
  (overCart a).pullU m

lemma pull_scal (m : ℕ) :
    (scal M m).Maps (scal N m) σ (pull a m).cdga.arrow :=
  (overCart a).pullU_scal m

class Facts : Prop where
  finite {A : Type} [CommRing A] [IsNoetherianRing A]
    {J : Type} [SmallCategory J] (M : J ⥤ SchFT A) (hp : ∀ i, IsProjective (M.obj i).π)
    (m : ℕ) (W : Cell J) (i : ℤ) :
    Module.Finite A ((u M m).hcell W i)
  baseChange {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A]
    {σ : A →+* B} (S : Submonoid A) (hl : letI := σ.toAlgebra; IsLocalization S B)
    {J : Type} [SmallCategory J] {M : J ⥤ SchFT A} {N : J ⥤ SchFT B}
    (a : SFT.CartNat (Sp.map σ) N M) (m : ℕ) (W : Cell J) (i : ℤ) :
    IsBC σ ((pull a m).hcell W i)

/-! Thus after localization one can compute in ordinary de Rham of smooth schemes. -/

abbrev dScal (M : J ⥤ SchFT A) := constMap (fam M) (ident A).spSections

variable [Tray.Poincare.{0}]

abbrev compD (r : Ready (fam M) m) (W : Cell J) (i : ℤ) :
    (u M m).hcell W i →+ (forms (fam M)).hcell W i :=
  (r.comparison (ident A)).hcell W i

lemma compD_isBC (r : Ready (fam M) m) (hs : ∀ i, Smooth (M.obj i).π) (W : Cell J) (i : ℤ) :
    let := (dScal M).scalar
    IsBC (.id A) (compD r W i) := by
  let := (dScal M).scalar
  let f : (u M m).hcell W i →ₗ[A] (forms (fam M)).hcell W i :=
    ⟨(compD r W i).toAddHom, (r.comparison_scal (ident A)).hcell_act_map⟩
  refine (IsBC.iff_bijective_id f).mpr ?_
  exact ((r.allows (ident A)).basicFull_fq (r.level (ident A))
    (LogSch.unitsChart_fam_good fun i => LogSch.Hom.HasCoord.units _ (hs i))
    (fun h => (ENat.natCast_ne_top _ h).elim)).bijective_hcell W i

lemma localized [Facts] [IsNoetherianRing A]
    (S : Submonoid A) (hl : letI := σ.toAlgebra; IsLocalization S B)
    (r : Ready (fam N) m) (hs : ∀ i, Smooth (N.obj i).π) (W : Cell J) (i : ℤ) :
    let := (dScal N).scalar
    IsBC σ (((overCart a).pullD r).hcell W i) := by
  let := (dScal N).scalar
  have e : ⇑(((overCart a).pullD r).hcell W i) = fun x => compD r W i ((pull a m).hcell W i x) :=
    funext fun x => CDGACoeffs.Map.hcell_post _ _ x
  rw [e]
  exact (compD_isBC r hs W i).comp (Facts.baseChange S hl a m W i)

end OAI.NumberTheory.Transcendence.Deep.SchemeU
