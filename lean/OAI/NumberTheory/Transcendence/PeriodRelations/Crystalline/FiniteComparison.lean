module

import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.Diagram
public import OAI.NumberTheory.Transcendence.Deep.TraySh.OmegaApply

/-!
# The comparison roof in a fixed thickness

If X lifts X₀, we have

`U_coarse(X₀) ← U_fine(X) → forms(X)`.

Here U_coarse uses PD on p, U_fine uses the zero PD ideal. Both at full
length this time (we will work in p-primary thickness). Natural in
maps of lifts; contravariance on mere special fibres lives on the left.
Both arrows will be quasi-isms under coordinate hypotheses in this
setting. This file defines the maps.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory AlgebraicGeometry
open PLRingSh.Chart (Valid)

attribute [local irreducible] TraySh.U TraySh.U.map

namespace Fine

variable {R S T V : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing V]

lemma valid (X : Fam R) : (baseChart X).Valid (.basic R) :=
  (baseChart X).valid_zero _ rfl

abbrev tray (X : Fam R) : TraySh X.site := (valid X).univ ⊤

abbrev scal (X : Fam R) : (tray X).cdga.ConstMap R := ((valid X).base ⊤).scal

lemma pd (σ : R →+* S) : (PDBase.basic R).Map (.basic S) (baseLogMap σ) :=
  PDBase.map_of_zero _ _ rfl _

variable {X : Fam R} {Y : Fam S} {Z : Fam T} {σ : R →+* S} {τ : S →+* T}

def trMap (f : Across σ Y X) : TraySh.Map f.hom.geom (tray X) (tray Y) :=
  (valid X).map (valid Y) le_rfl (pd σ) f.hom.pl f.chart

abbrev map (f : Across σ Y X) := (trMap f).arrow

lemma maps (f : Across σ Y X) :
    (scal X).Maps (scal Y) σ (map f).cdga :=
  (valid X).map_scal (valid Y) le_rfl (pd σ) _ f.chart

lemma map_id {f : Across (.id _) X X} (h : f.hom = 𝟙 _) :
    map f = .id _ := by
  unfold map trMap
  rw [← TraySh.Map.id_arrow, ← Valid.map_id]
  apply Valid.map_arrow_congr baseLogMap_id
  rw [h]
  exact (LogSch.id_pl _).trans (PLRingSh.Map.id_arrow _).symm

lemma map_comp {ρ : R →+* T} {f : Across σ Y X} {g : Across τ Z Y}
    {r : Across ρ Z X} (s : τ.comp σ = ρ) (e : g.hom ≫ f.hom = r.hom) :
    (map g).comp (map f) = map r := by
  unfold map trMap
  rw [← TraySh.Map.comp_arrow, Valid.comp_map (h' := g.chart) (h := f.chart)]
  apply Valid.map_arrow_congr ((baseLogMap_comp _ _).symm.trans (congrArg baseLogMap s))
  rw [PLRingSh.Map.comp_arrow, ← LogSch.comp_pl, e]

lemma map_square {Y' : Fam V} {σ' : R →+* V} {τ' : V →+* T}
    {f : Across σ Y X} {g : Across τ Z Y} {f' : Across σ' Y' X} {g' : Across τ' Z Y'}
    (s : τ.comp σ = τ'.comp σ') (e : g.hom ≫ f.hom = g'.hom ≫ f'.hom) :
    (map g).comp (map f) = (map g').comp (map f') :=
  (map_comp (r := f'.compOver g' rfl) s (e.trans (f'.compOver_hom ..).symm)).trans
    (map_comp rfl (f'.compOver_hom ..).symm).symm

section Forms

variable (hx : X.π.HasCoord) (hy : Y.π.HasCoord)

include hx in
lemma allows : X.diff.AllowsBase (baseChart X) := PLRingSh.Chart.pull_allows _ _ hx.cancel

abbrev dtray := (allows hx).tray (.basic R)

abbrev dmap (f : Across σ Y X) : TraySh.Map f.hom.geom (dtray hx) (dtray hy) :=
  (allows hx).map _ (allows hy) _ (pd σ) f.allows f.chart

lemma dmap_cdga (f : Across σ Y X) : (dmap hx hy f).arrow.cdga = formsMap f := rfl

abbrev eval : (tray X).Hom (dtray hx) :=
  (allows hx).fineFull (.basic R) rfl (dtray hx).at_top

def toForms : (tray X).cdga.Arrow (forms X) := (eval hx).arrow.cdga

lemma forms_maps :
    (scal X).Maps (formsScalar X) (.id _) (toForms hx) :=
  (allows hx).fineFull_scal (.basic R) rfl _

lemma eval_nat (f : Across σ Y X) :
    (dmap hx hy f).arrow.comp (eval hx).arrow =
      (eval hy).arrow.comp (map f) := by
  rw [map, ← TraySh.Map.pre_arrow, ← TraySh.Map.post_arrow]
  exact congrArg TraySh.Map.arrow <|
    (allows hx).fineFull_nat _ rfl _ (allows hy) _ le_rfl (pd σ) f.allows f.chart rfl _

lemma forms_nat (f : Across σ Y X) :
    (formsMap f).comp (toForms hx) = (toForms hy).comp (map f).cdga := by
  rw [← dmap_cdga hx hy f]
  unfold toForms
  rw [← TraySh.Arrow.comp_cdga, ← TraySh.Arrow.comp_cdga, eval_nat]

lemma safe {N : ℕ} (h : 0 < N) (hn : (N : R) = 0) :
    (PDBase.basic R).tray.Safe ⊤ :=
  (PDBase.basic R).tray_safe.mpr fun _ => ⟨N, h, hn⟩

lemma eval_fq [Tray.Poincare.{0}] {N : ℕ} (h : 0 < N) (hn : (N : R) = 0) :
    (eval hx).FQ :=
  (allows hx).fineFull_fq _ rfl _
    ((LogSch.unitsChart_isAffine R).pull_good (PDBase.basic R).cancel hx) (safe h hn)

end Forms

variable {p : ℕ} [Fact p.Prime]
variable {k l : Type} [CommRing k] [CommRing l]
variable {a : Base p R k} {b : Base p S l}
    (h : IsNilpotent (p : R)) (i : IsNilpotent (p : S))
    {X₀ : Fam k} {Y₀ : Fam l}

omit [Fact p.Prime] in
lemma chart_drop (d : Across a.red X₀ X) :
    (baseChart X).post d.hom.pl = (a.chart X₀).pre (.id _) :=
  d.chart

lemma drop_pd (h : IsNilpotent (p : R)) :
    (PDBase.basic R).Map (Base.pd h) (.id _) :=
  PDBase.map_of_zero _ _ rfl _

/-- Fine U to coarse U. -/
abbrev drop (d : Across a.red X₀ X) :
    TraySh.Map d.hom.geom (tray X) (a.tray h X₀) :=
  (valid X).map (a.valid h X₀) le_rfl (drop_pd h) d.hom.pl (chart_drop d)

lemma drop_maps (d : Across a.red X₀ X) :
    (scal X).Maps (a.coeff h X₀) (.id _) (drop h d).arrow.cdga :=
  (valid X).map_scal _ _ _ _ (chart_drop d)

lemma drop_nat (dx : Across a.red X₀ X) (dy : Across b.red Y₀ Y)
    (α : Base.Arrow a b) (f : Across σ Y X) (g : Across α.res Y₀ X₀)
    (s : σ = α.scal) (e : g.hom ≫ dx.hom = dy.hom ≫ f.hom) :
    (α.trMap h i g).arrow.comp (drop h dx).arrow = (drop i dy).arrow.comp (map f) := by
  subst σ
  unfold Base.Arrow.trMap drop map trMap
  rw [← TraySh.Map.comp_arrow, ← TraySh.Map.comp_arrow,
    Valid.comp_map, Valid.comp_map (h := f.chart)]
  apply Valid.map_arrow_congr rfl
  rw [PLRingSh.Map.comp_arrow, PLRingSh.Map.comp_arrow, ← LogSch.comp_pl,
    ← LogSch.comp_pl, e]

end Fine

/-! ## Comparison on stalks -/

namespace Fine

open Tray

variable [Poincare.{0}]

/-- Pass quasi-isomorphism through a square of evaluations on charts. -/
lemma by_charts {B B' T T' : Tray.{0}} {P P' : PLRing.{0,0}}
    {f : B.res.Hom P} {f' : B'.res.Hom P'}
    (s : B.Safe ⊤) (s' : B'.Safe ⊤)
    (b : B.Hom B') (p : P.Hom P') (h : p.comp f = f'.comp b.res)
    (d : UBase f T) (d' : UBase f' T') (φ : T.Hom T')
    (e : d.map φ = d'.pull b p h)
    (hd : d.Chart.{0} ⊤) (hd' : d'.Chart.{0} ⊤)
    (q : φ.cx.Qiso) :
    (U.map (le_refl ⊤) b p h).cx.Qiso := by
  have ev := (U.eval_fq' hd s)
  have ev' := (U.eval_fq' hd' s')
  have qa := (plusBase_fq T.at_top (d.base.safe s)).qiso
  have qa' := (plusBase_fq T'.at_top (d'.base.safe s')).qiso
  have qp : (φ.plus (le_refl ⊤)).cx.Qiso := by
    apply qa.cancel_right
    change (((φ.plus _).comp (T.plusBase ⊤)).cx).Qiso
    rw [φ.plus_base]
    exact qa'.comp q
  apply ev'.qiso.cancel_left
  change ((U.eval ⊤ d').comp _).cx.Qiso
  rw [← U.eval_naturality _ b p h φ d d' e]
  exact qp.comp ev.qiso

lemma stalk_qiso {B P P' : PLRing.{0,0}} {d d' : PDBase B}
    (hf : d.π = 0) (s : d.tray.Safe ⊤) (s' : d'.tray.Safe ⊤)
    {c : B.Hom P} {c' : B.Hom P'} {D : Diff P.log}
    (a : D.AllowsBase c) (good : D.GoodBase c)
    {v : d.Valid c} {v' : d'.Valid c'}
    (m : d.Map d' (.id _))
    (p : P.Hom P') (w : p.comp c = c'.comp (.id _))
    (hp : p.IsQuot (Ideal.span {c.ring d'.π})) :
    (v.map v' (le_refl ⊤) m p w).cx.Qiso := by
  have : p.comp c = c' := w
  subst c'
  have i : D.Allows D (PLRing.Hom.id P).log := .id _
  let φ := a.map d a d' m i rfl
  obtain ⟨r,hr⟩ : ∃ r : P'.Hom (a.tray d').res, r.comp p = a.drop d' :=
    ⟨_, hp.lift_comp (a.tray d').res_isLog _ (a.drop_quot d').ker.ge⟩
  refine by_charts s s' _ _ _ _ _ φ ?_ (a.fine_chart d hf good s)
    (a.eval_chart d' p v' r hr (fun {T} _ _ => hp.ext T.res_isLog) good s') ?_
  · exact UBase.ext (a.map_base ..)
      ((a.map_drop d a d' m i _).trans hr.symm)
  · change (Diff.Allows.id D).map.cx.Qiso
    rw [Diff.Allows.map_id]
    exact Cx.Hom.qiso_id

end Fine

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k]

/-- We are in the ordinary mod p situation. -/
structure Base.ModP (a : Base p R k) : Prop where
  surj : Function.Surjective a.red
  ker : RingHom.ker a.red = Ideal.span {(p : R)}

lemma Base.ModP.reduction {a : Base p R k} (m : a.ModP)
    {X : Fam R} {X₀ : Fam k}
    {d : Across a.red X₀ X} (c : d.IsBC) :
    (baseChart X).IsReduction (Ideal.span {(p : R)}) d.hom :=
  (PLRingSh.Chart.IsReduction.of_affine (φ := baseLogMap a.red)
    (LogSch.unitsChart_isAffine R) (LogSch.unitsChart_isAffine k)
    m.surj m.ker (Prelog.unitsMap_strict _)
    (LogSch.Hom.pull_unitsChart a.red)).baseChange c.strict c.sq

namespace Fine

variable [Fact p.Prime] [Tray.Poincare.{0}]
variable {a : Base p R k} {X : Fam R} {X₀ : Fam k}

omit [Tray.Poincare] in
lemma safe_p (h : IsNilpotent (p : R)) : (PDBase.basic R).tray.Safe ⊤ := by
  obtain ⟨n,h⟩ := h
  exact safe (pow_pos (Fact.out : p.Prime).pos n) (by rwa [Nat.cast_pow])

attribute [local semireducible] TraySh.U TraySh.U.map

lemma drop_qiso (h : IsNilpotent (p : R)) (m : a.ModP)
    (hx : X.π.HasCoord) {d : Across a.red X₀ X} (c : d.IsBC) :
    (drop h d).cdga.cx.Qiso := by
  intro x
  have r := m.reduction c
  have t := stalk_qiso (v := valid X (d.hom.geom x)) (v' := a.valid h X₀ x) rfl (safe_p h) (Base.pd_safe h)
    (allows hx _) ((LogSch.unitsChart_isAffine R).pull_good (PDBase.basic R).cancel hx _)
    (drop_pd h) (d.hom.stalkMap x) (PLRingSh.Chart.congr_stalk (chart_drop d) x)
    ⟨r.strict x, X₀.total.isLog x, r.stalk_surjective x,
      by rw [Base.pd_pi, r.ker_stalk, Ideal.map_span, Set.image_singleton]⟩
  exact t

attribute [local irreducible] TraySh.U TraySh.U.map

lemma drop_rg (h : IsNilpotent (p : R)) (m : a.ModP)
    (hx : X.π.HasCoord) {d : Across a.red X₀ X} (c : d.IsBC) :
    (drop h d).arrow.cdga.cx.rg.Qiso := by
  have ho := (m.reduction c).homeo ((Ideal.span_singleton_le_iff_mem _).mpr h)
  exact CxSh.Arrow.qiso_rg_of_closed _
    ho.isClosedEmbedding (drop_qiso h m hx c)
    (fun x hx => False.elim (hx (ho.surjective x)))
    ⟨0, fun x => let T := (a.tray h X₀).stalk x; T.isGE_zero T.nonneg⟩

lemma eval_rg {N : ℕ} (h : 0 < N) (hn : (N : R) = 0) (hx : X.π.HasCoord) :
    (toForms hx).cx.rg.Qiso :=
  CxSh.Arrow.qiso_rg_of_closed _ Topology.IsClosedEmbedding.id
    (eval_fq hx h hn).cx (fun x hx => False.elim (hx ⟨x,rfl⟩))
    ⟨0, fun x => let T := (dtray hx).stalk x; T.isGE_zero T.nonneg⟩

end Fine

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
