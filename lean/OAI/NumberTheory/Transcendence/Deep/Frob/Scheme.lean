module

public import OAI.NumberTheory.Transcendence.Deep.Frob.LogStalk
public import OAI.NumberTheory.Transcendence.Deep.Frob.LiftChart
import OAI.NumberTheory.Transcendence.Deep.Frob.LocalizedStalk
public import OAI.NumberTheory.Transcendence.Geo.Log.Chart
public import OAI.NumberTheory.Transcendence.Shared.SchemeFrobenius
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Defs
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Sp
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
public import OAI.NumberTheory.Transcendence.Deep.Frob.MainPD

/-!
# Log schemes and Frobenius

Geometric ingredients for crystalline operations:

* The coordinate hypothesis `LogSch.Hom.HasCoord`, its stability under strict base
  change, and recognition of local models via ordinary smooth coordinates. Includes
  affine charts, étaleness of separable extensions of fields and of usual étale maps.
* Absolute log Frobenius, also for family diagrams, and a relative version.
* `IsReduction`: strict closed reduction cut out by an ideal from an affine chart.
  We give descriptions via base change, stalk equations, topology, and lifting.
* `Crys.Base`: the affine log PD bases used for operations. Morphisms must respect
  the chart but strictness isn't required.

-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {S T U : LogSch}

namespace LogSch

/-- Integrality of the log structure (monoid stalks are cancellative). -/
def IsCancel (S : LogSch) : Prop := ∀ x : S.X, IsCancelMul (S.M x)

lemma Hom.IsStrict.isCancel {f : S ⟶ T} (hf : f.IsStrict) (ht : T.IsCancel) :
    S.IsCancel :=
  fun x => (hf x).isCancel_target (S.isLog x) (ht _)

lemma units_isCancel (X : Scheme.{0}) : (units X).IsCancel :=
  fun x => inferInstanceAs (IsCancelMul (X.Os x)ˣ)

namespace Hom

/-- Coordinate hypothesis used in calculating crystalline cohomology.
Includes integrality of the log structure on the total space. -/
structure HasCoord (f : S ⟶ T) : Prop where
  cancel : S.IsCancel
  stalk (x : S.X) : PLRing.Hom.HasCoord.{0} (f.stalkMap x)

/-- Lifting étale. -/
def IsEt (f : S ⟶ T) : Prop :=
  ∀ x : S.X, PLRing.Hom.IsEt.{0} (f.stalkMap x)

variable {f : S ⟶ T} {g : T ⟶ U}

lemma IsEt.hasCoord (hf : f.IsEt) (hs : S.IsCancel) : f.HasCoord :=
  ⟨hs, fun x => (hf x).hasCoord⟩

lemma IsEt.comp (hf : f.IsEt) (hg : g.IsEt) : (f ≫ g).IsEt := by
  intro x
  rw [comp_stalkMap]
  exact (hf x).comp (hg _)

lemma HasCoord.comp (hf : f.HasCoord) (hg : g.HasCoord) : (f ≫ g).HasCoord :=
  ⟨hf.cancel, fun x => by rw [comp_stalkMap]; exact (hf.stalk x).comp (hg.stalk _)⟩

lemma IsEt.of_iso (hf : f.IsStrict) [IsIso f.hom] : f.IsEt :=
  fun x => .of_bijective (hf x) (ConcreteCategory.bijective_of_isIso (f.hom.stalkMap x))

lemma IsEt.id : IsEt (𝟙 S) :=
  have : IsIso (𝟙 S : S ⟶ S).hom := by rw [id_hom]; infer_instance
  of_iso (.id S)

lemma HasCoord.id (hc : S.IsCancel) : HasCoord (𝟙 S) :=
  IsEt.id.hasCoord hc

end Hom
end LogSch

namespace PLRingSh.Chart

variable {B : PLRing.{0, 0}}

lemma IsStrict.isCancel {c : LogSch.Chart B S} (hc : c.IsStrict) (hb : IsCancelMul B.M) :
    S.IsCancel :=
  fun x => (hc x).isCancel_target (S.isLog x) hb

lemma IsAffine.isEt {c : LogSch.Chart B S} (hc : c.IsAffine) (x : S.X) :
    PLRing.Hom.IsEt.{0} (c.stalk x) :=
  .localization (hc.strict x) _ (hc.isLocalization x)

lemma IsAffine.hasCoord {d : LogSch.Chart B T} (hd : d.IsAffine)
    {f : S ⟶ T} (hf : f.HasCoord) (x : S.X) :
    PLRing.Hom.HasCoord.{0} ((d.pull f).stalk x) :=
  (hf.stalk x).comp (hd.isEt _).hasCoord

lemma IsAffine.allows {d : LogSch.Chart B T} (hd : d.IsAffine) (ht : T.IsCancel)
    (f : S ⟶ T) (x : S.X) :
    (Diff.rel (f.stalkMap x).log).Allows (Diff.rel ((d.pull f).stalk x).log) (.id _) :=
  (hd.isEt _).allows (ht _) _

lemma IsAffine.isEt_of {A : PLRing.{0, 0}}
    {c : LogSch.Chart A S} (hc : c.IsAffine)
    {d : LogSch.Chart B T} (hd : d.IsAffine)
    {φ : B.Hom A} (hφ : PLRing.Hom.IsEt.{0} φ)
    {f : S ⟶ T} (e : c.pre φ = d.pull f) :
    f.IsEt := by
  intro x
  refine .of_comp ?_ (hd.isEt _)
  change PLRing.Hom.IsEt ((d.pull f).stalk x)
  rw [← e]
  exact (hc.isEt x).comp hφ

end PLRingSh.Chart

namespace LogFam.Map

variable {u : S ⟶ T} {A : LogFam S} {B : LogFam T} {f : A.Map B u}

lemma IsBC.isCoord (h : f.IsBC) (x : A.X)
    {ι : Type*} {z : ι → (B.total.stalk (f.hom.hom x)).Term}
    (hz : PLRing.Hom.IsCoord.{0} (B.π.stalkMap (f.hom.hom x)) z) :
    PLRing.Hom.IsCoord.{0} (A.π.stalkMap x) ((f.hom.stalkMap x).term ∘ z) :=
  hz.baseChange (f.w_stalk x) (h.sq.localizedPushout_mapOs x)
    (h.base.stalkMap' ..) (h.strict x)

lemma IsBC.hasCoord (h : f.IsBC) (hb : B.π.HasCoord) : A.π.HasCoord := by
  refine ⟨h.strict.isCancel hb.cancel, fun x => ?_⟩
  obtain ⟨_, _, _, hz⟩ := hb.stalk (f.hom.hom x)
  exact (h.isCoord x hz).hasCoord

end LogFam.Map

namespace LogSch

def IsMod (S : LogSch) (p : ℕ) : Prop := (p : Γ(S.X, ⊤)) = 0

lemma IsMod.map {p : ℕ} (ht : T.IsMod p) (f : S ⟶ T) : S.IsMod p :=
  f.hom.natCast_zero p ht

variable (p : ℕ) [Fact p.Prime]

/-- Absolute log Frobenius. -/
def frob (h : S.IsMod p) : S ⟶ S where
  hom := S.X.frobenius p h
  log := {
    stalk := fun x => {
      map := powMonoidHom p
      comm := fun m => (map_pow (S.α x) m p).trans
        (S.X.frobenius_stalkMap p h x _).symm
    }
    good := fun _ _ hg => PrelogSh.good_pow ((𝟙 S : S ⟶ S).log.good hg) p
  }

@[simp] lemma frob_hom (h : S.IsMod p) :
    (frob p h).hom = S.X.frobenius p h := rfl

@[simp] lemma frob_rawMap (h : S.IsMod p) (m : S.log.Raw) :
    (frob p h).rawMap m = m ^ p := rfl

@[reassoc] lemma frob_naturality (hs : S.IsMod p) (ht : T.IsMod p) (f : S ⟶ T) :
    f ≫ frob p ht = frob p hs ≫ f :=
  Hom.ext (Scheme.frobenius_naturality p hs ht f.hom) (fun m => map_pow f.rawMap m p)

end LogSch

def PLRing.frob (p : ℕ) [Fact p.Prime] {B : PLRing} (h : (p : B.A) = 0) : B.Hom B where
  ring := Scheme.powMapChar _ p h 1
  log := {
    map := powMonoidHom p
    comm := fun _ => (map_pow _ _ _).trans (by rw [Scheme.powMapChar_apply, pow_one])
  }

@[simp] lemma PLRing.frob_ring (p : ℕ) [Fact p.Prime] {B : PLRing}
    (h : (p : B.A) = 0) (x : B.A) :
    (frob p h).ring x = x ^ p := by
  change x ^ p ^ 1 = _
  rw [pow_one]

@[simp] lemma PLRing.frob_map (p : ℕ) [Fact p.Prime] {B : PLRing}
    (h : (p : B.A) = 0) (m : B.M) :
    (frob p h).map m = m ^ p := rfl

namespace PLRingSh.Chart

variable {B : PLRing.{0, 0}} (c : LogSch.Chart B S) {p : ℕ}

include c in
lemma isMod (h : (p : B.A) = 0) : S.IsMod p :=
  c.geom.natCast_zero p (Scheme.natCast_zero_Sp p h)

lemma pull_frob [Fact p.Prime] (h : (p : B.A) = 0) :
    c.pull (LogSch.frob p (c.isMod h)) = c.pre (PLRing.frob p h) := by
  apply ext_raw
  · intro x
    rw [pre_ring, PLRing.frob_ring, map_pow]
    exact funext fun z => S.X.frobenius_stalkMap p _ z _
  · intro m
    rw [pre_map, PLRing.frob_map, map_pow]; rfl

end PLRingSh.Chart

namespace LogFam

open LogSch

variable {p : ℕ} [Fact p.Prime] {J : Type*} [Category* J]

/-- Absolute Frobenius in a family diagram. -/
def dFrob (F : J ⥤ LogFam S) (hs : S.IsMod p) : DMap F F (frob p hs) where
  app i := ⟨frob p (hs.map (F.obj i).π), (frob_naturality ..).symm⟩
  naturality _ := frob_naturality ..

lemma dFrob_hom (F : J ⥤ LogFam S) (hs : S.IsMod p) (i : J) :
    ((dFrob F hs).app i).hom = frob p (hs.map (F.obj i).π) := rfl

namespace DMap

variable {F : J ⥤ LogFam S} {G : J ⥤ LogFam T} {H : J ⥤ LogFam U}
variable {u : S ⟶ U} {v : T ⟶ U} {y : DMap G H v}

/-- Relative Frobenius from `F/U` to the base change `G` of `H/U`, using
a Frobenius compatibility on base maps and a family morphism `F → H`.
Only `S` must be killed by `p`. -/
def IsBC.relFrob (h : y.IsBC) (x : DMap F H u) (hs : S.IsMod p)
    (w : S ⟶ T) (e : w ≫ v = frob p hs ≫ u) : DMap F G w :=
  h.lift (x.comp (dFrob F hs)) w e


@[reassoc (attr := simp)] lemma IsBC.relFrob_hom (h : y.IsBC) (x : DMap F H u) (hs : S.IsMod p)
    (w : S ⟶ T) (e : w ≫ v = frob p hs ≫ u) (i : J) :
    ((h.relFrob x hs w e).app i).hom ≫ (y.app i).hom =
      frob p (hs.map (F.obj i).π) ≫ (x.app i).hom :=
  h.lift_hom (x.comp (dFrob F hs)) w e i

end DMap
end LogFam
end OAI.NumberTheory.Transcendence

universe w u v

namespace RingHom

open Function

variable {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}

lemma nilEt_iff :
    NilEt.{w} f ↔
    ∀ {T S : Type w} [CommRing T] [CommRing S] {g : T →+* S},
    Surjective g → ker g ≤ nilradical T →
    ∀ {a : A →+* T} {b : B →+* S}, g.comp a = b.comp f →
    ∃! c : B →+* T, g.comp c = b ∧ c.comp f = a := by
  constructor
  · intro h _ _ _ _ g hs hn a b e
    have hn' : ∀ x, g x = 0 → IsNilpotent x :=
      fun x hx => mem_nilradical.mp (hn hx)
    obtain ⟨c, rfl, rfl, -⟩ := h.lift hs hn' e Empty.elim (fun i => i.elim)
    exact ⟨c, ⟨rfl, rfl⟩, fun d hd => h.ext hs hn' hd.1 hd.2 (fun i => i.elim)⟩
  · intro h
    constructor
    · intro T S _ _ g hs hn a b e _ _
      obtain ⟨c, ⟨hc, hc'⟩, -⟩ := h hs (fun x hx => mem_nilradical.mpr (hn x hx)) e
      exact ⟨c, hc, hc', fun i => i.elim⟩
    · intro T S _ _ g hs hn a b e hf _
      exact (h hs (fun x hx => mem_nilradical.mpr (hn x hx)) (comp_assoc f b g).symm).unique
        ⟨e, hf⟩ ⟨rfl, rfl⟩

lemma Etale.nilEt (hf : f.Etale) : NilEt.{w} f :=
  nilEt_iff.mpr (fun hs hn _ _ e => hf.lift_nil hs hn e)

lemma NilEt.of_cover [Algebra A B] {ι : Type*}
    (K : ι → Subalgebra A B) (dir : Directed (· ≤ ·) K)
    (cover : ∀ x, ∃ i, x ∈ K i)
    (h : ∀ i, NilEt.{w} (algebraMap A (K i))) :
    NilEt.{w} (algebraMap A B) := by
  refine nilEt_iff.mpr ?_
  intro T S _ _ g hs hn a b e
  let := a.toAlgebra
  have h' (i : ι) : ∃! c : K i →ₐ[A] T, ∀ x, g (c x) = b x := by
    obtain ⟨c, ⟨hc, hc'⟩, hu⟩ := (nilEt_iff.mp (h i)) hs hn
      (b := b.comp (K i).val.toRingHom) e
    refine ⟨⟨c, DFunLike.congr_fun hc'⟩, DFunLike.congr_fun hc, fun d hd => ?_⟩
    have H := DFunLike.congr_fun <| hu d.toRingHom ⟨RingHom.ext hd, RingHom.ext d.commutes⟩
    exact AlgHom.ext H
  choose c hc using fun i => (h' i).exists
  have : Nonempty ι := (cover 0).nonempty
  have htop : ⊤ ≤ iSup K := fun x _ => (cover x).elim fun i hi => le_iSup K i hi
  have hc' (i j : ι) (hle : K i ≤ K j) :
      c i = (c j).comp (Subalgebra.inclusion hle) :=
    (h' i).unique (hc i) (fun x => hc j (Subalgebra.inclusion hle x))
  let d := (Subalgebra.iSupLift K dir c hc' ⊤ htop).comp Subalgebra.topEquiv.symm.toAlgHom
  have hd {i : ι} {x : B} (hx : x ∈ K i) : d x = c i ⟨x, hx⟩ :=
    Subalgebra.iSupLift_of_mem K (dir := dir) (hf := hc') _ hx
  refine ⟨d.toRingHom, ⟨RingHom.ext (fun x => ?_), RingHom.ext d.commutes⟩, ?_⟩
  · obtain ⟨i, hx⟩ := cover x
    change g (d x) = _
    rw [hd hx]
    exact hc i _
  · rintro f ⟨hf, hf'⟩
    let f' : B →ₐ[A] T := ⟨f, DFunLike.congr_fun hf'⟩
    refine RingHom.ext fun x => ?_
    obtain ⟨i, hx⟩ := cover x
    have : f'.comp (K i).val = c i :=
      (h' i).unique (fun y => DFunLike.congr_fun hf y.1) (hc i)
    exact (DFunLike.congr_fun this ⟨x, hx⟩).trans (hd hx).symm

lemma NilEt.field (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] : NilEt.{w} (algebraMap K L) := by
  classical
  let E := fun s : Finset L => IntermediateField.adjoin K (s : Set L)
  refine of_cover (fun s => (E s).toSubalgebra) ?_ ?_ ?_
  · exact (show Monotone (fun s => (E s).toSubalgebra) from fun _ _ hle =>
      IntermediateField.adjoin.mono _ _ _ hle).directed_le
  · exact fun x => ⟨{x}, IntermediateField.subset_adjoin K _ (by simp)⟩
  · intro s
    have : FiniteDimensional K (E s) :=
      IntermediateField.finiteDimensional_adjoin (fun x _ =>
        Algebra.IsSeparable.isIntegral K x)
    exact Etale.nilEt <| etale_algebraMap.mpr (show Algebra.Etale K (E s) from
      ⟨Algebra.FormallyEtale.of_isSeparable ..,
        Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩)

end RingHom

lemma AlgebraicGeometry.Scheme.Hom.Chart.nilCoord
    {X Y : Scheme.{u}} {f : X ⟶ Y} {x : X} {ι : Type*}
    [Finite ι] {z : ι → X.Os x} (h : f.Chart x z) :
    RingHom.NilCoord.{w} (f.mapOs x) z where
  lift hs hn := h.coord.lift_mapOs_nil hs (fun x hx => mem_nilradical.mpr (hn x hx))
  ext _ hn := h.ext_mapOs_nil (fun x hx => mem_nilradical.mpr (hn x hx))

namespace OAI.NumberTheory.Transcendence

variable {S T : LogSch} {f : S ⟶ T}

namespace LogSch.Hom

variable {ι κ : Type*} [Finite ι] [Finite κ] {x : S.X}

lemma isCoord_strict (hs : f.IsStrict) {y : ι → S.X.Os x} (hc : f.hom.Chart x y) :
    PLRing.Hom.IsCoord.{0} (f.stalkMap x) (Sum.inl ∘ y) :=
  .of_strict (hs x) hc.nilCoord

lemma isCoord_free (ht : T.TrivialAt (f.hom x)) {z : ι → S.M x} {y : κ → S.X.Os x}
    (hz : (S.log.stalk x).IsFreeChart z)
    (hc : f.hom.Chart x (Sum.elim (S.α x ∘ z) y)) :
    PLRing.Hom.IsCoord.{0} (f.stalkMap x) ((S.stalk x).logTerms z y) :=
  .of_free ht hz hc.nilCoord

lemma IsEt.of_strict (hs : f.IsStrict) (he : Etale f.hom) : f.IsEt := by
  intro x
  exact .of_strict (hs x) (Scheme.Hom.chart_empty.mpr
    (Scheme.Hom.etale_iff_forall_etaleAt.mp he x)).nilCoord

lemma HasCoord.of_strict (hs : f.IsStrict) (ht : T.IsCancel) (h : Smooth f.hom) :
    f.HasCoord := by
  refine ⟨hs.isCancel ht, fun x => ?_⟩
  obtain ⟨_, hc⟩ := (Scheme.Hom.smooth_iff_forall_smoothAt.mp h x).exists_chart
  exact (isCoord_strict hs hc).hasCoord

lemma HasCoord.units {X Y : Scheme.{0}} (f : X ⟶ Y) (h : Smooth f) :
    (unitsMap f).HasCoord :=
  of_strict (unitsMap_strict f) (units_isCancel Y) h

lemma HasCoord.of_free (ht : ∀ x, T.TrivialAt (f.hom x))
    (h : ∀ x : S.X, ∃ (ι : Type) (_ : Finite ι) (z : ι → S.M x),
      (S.log.stalk x).IsFreeChart z ∧ f.hom.Coord x (S.α x ∘ z)) :
    f.HasCoord := by
  constructor
  · intro x
    obtain ⟨_, _, _, hz, -⟩ := h x
    exact hz.isCancel (S.isLog x)
  · intro x
    obtain ⟨_, _, _, hz, h'⟩ := h x
    obtain ⟨_, hc⟩ := h'.exists_chart
    exact (isCoord_free (ht x) hz hc).hasCoord

lemma pull_unitsChart {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    (unitsChart A).pull (unitsMap (Sp.map φ)) =
      (unitsChart B).pre (Prelog.unitsMap φ).bundle :=
  fromSp_ext _ (by
    rw [PLRingSh.Chart.geom_pre, PLRingSh.Chart.geom_pull]
    rw [unitsChart_geom, unitsChart_geom, unitsMap_hom]
    exact (Category.comp_id (Sp.map φ)).trans (Category.id_comp _).symm)

lemma IsEt.spMap {A B : Type} [CommRing A] [CommRing B]
    {φ : A →+* B} (h : RingHom.NilEt.{0} φ) :
    (unitsMap (Sp.map φ)).IsEt :=
  (unitsChart_isAffine B).isEt_of (unitsChart_isAffine A)
    (φ := (Prelog.unitsMap φ).bundle)
    (.of_strict (Prelog.unitsMap_strict _) h)
    (pull_unitsChart φ).symm

end LogSch.Hom
end OAI.NumberTheory.Transcendence

open Scheme.IdealSheafData

lemma CategoryTheory.IsPullback.closed_ker {X Y Z W : Scheme.{u}}
    {f : X ⟶ Z} {i : Y ⟶ Z} {j : W ⟶ X} {g : W ⟶ Y}
    (sq : IsPullback j g f i) (hi : IsClosedImmersion i) :
    IsClosedImmersion j ∧ j.ker = i.ker.comap f := by
  rw [← sq.isoPullback_hom_fst]
  exact ⟨inferInstance, (Scheme.Hom.ker_comp_of_isIso ..).trans
    (ker_fst_of_isClosedImmersion i f)⟩

namespace OAI.NumberTheory.Transcendence

variable {S T S₀ T₀ : LogSch} {A B : PLRing.{0, 0}}

namespace PLRingSh.Chart

variable (c : LogSch.Chart A S)

/-- Ideal induced by a chart. -/
def ideal (I : Ideal A.A) : S.X.IdealSheafData :=
  (Sp.ideal I).comap c.geom

lemma stalk_ideal (I : Ideal A.A) (x : S.X) :
    (c.ideal I).stalk x = I.map (c.stalk x).ring := by
  rw [ideal, stalk_comap, Sp.stalk_ideal, Ideal.map_map]
  congr 1
  exact RingHom.ext fun a => congrFun (DFunLike.congr_fun c.spCoord_geom a) x

lemma ideal_pull (I : Ideal A.A) (f : T ⟶ S) :
    (c.pull f).ideal I = (c.ideal I).comap f.hom := by
  rw [ideal, ideal, geom_pull, comap_comp]

lemma ideal_pre (φ : B.Hom A) (J : Ideal B.A) :
    (c.pre φ).ideal J = c.ideal (J.map φ.ring) := by
  rw [ideal, ideal, geom_pre, comap_comp, Sp.comap_ideal]

lemma ideal_mono : Monotone c.ideal := fun _ _ h =>
  (le_iff_stalk ..).mpr (fun x => by rw [stalk_ideal, stalk_ideal]; exact Ideal.map_mono h)

lemma ideal_bot : c.ideal ⊥ = ⊥ :=
  ext_stalk (fun _ => by rw [stalk_ideal, Ideal.map_bot, stalk_bot])

/-- Closed reduction by an ideal coming from the chart. -/
structure IsReduction (I : Ideal A.A) (i : S₀ ⟶ S) : Prop where
  strict : i.IsStrict
  closed : IsClosedImmersion i.hom
  ker : i.hom.ker = c.ideal I

namespace IsReduction

variable {c} {i : S₀ ⟶ S} {I : Ideal A.A} (hi : c.IsReduction I i)

include hi

lemma mono : Mono i :=
  have := hi.closed
  hi.strict.mono

lemma ker_stalk (x : S₀.X) :
    RingHom.ker (i.stalkMap x).ring = I.map (c.stalk (i.hom x)).ring := by
  have := hi.closed
  rw [← stalk_ideal, ← hi.ker]
  exact (i.hom.stalk_ker x).symm

lemma stalk_surjective (x : S₀.X) :
    Function.Surjective (i.stalkMap x).ring :=
  have := hi.closed
  i.hom.stalkMap_surjective x

set_option backward.isDefEq.respectTransparency false in
lemma homeo (hn : I ≤ nilradical A.A) : IsHomeomorph i.hom := by
  have := hi.closed
  have h := i.hom.isClosedEmbedding
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨h.continuous, h.isClosedMap, h.injective, fun x => ?_⟩
  change x ∈ Set.range i.hom
  rw [← h.isClosed_range.closure_eq, ← i.hom.support_ker, hi.ker, ideal, support_comap]
  exact (Sp.mem_support_ideal I (c.geom x)).mpr (hn.trans (nilradical_le_prime _))

lemma ideal_reduced : (c.pull i).ideal I = ⊥ := by
  rw [ideal_pull, ← hi.ker, comap_eq_bot_iff]

lemma exists_lift (f : T ⟶ S) (h : (c.pull f).ideal I = ⊥) : ∃ g : T ⟶ S₀, g ≫ i = f := by
  have := hi.closed
  rw [ideal_pull, ← hi.ker, comap_eq_bot_iff] at h
  exact ⟨_, hi.strict.lift_comp f _ (IsClosedImmersion.lift_fac i.hom f.hom h)⟩

lemma baseChange {f : T ⟶ S} {j : T₀ ⟶ T} {g : T₀.X ⟶ S₀.X}
    (hj : j.IsStrict) (sq : IsPullback j.hom g f.hom i.hom) :
    (c.pull f).IsReduction I j :=
  ⟨hj, (sq.closed_ker hi.closed).1, by
    rw [ideal_pull, ← hi.ker]
    exact (sq.closed_ker hi.closed).2⟩

omit hi

lemma id (c : LogSch.Chart A S) : c.IsReduction ⊥ (𝟙 S) :=
  ⟨.id S, by rw [LogSch.id_hom]; infer_instance, by simp [ideal_bot]⟩

lemma of_affine (hc : c.IsAffine) {d : LogSch.Chart B S₀} (hd : d.IsAffine)
    {φ : A.Hom B} (hs : Function.Surjective φ.ring) (hk : RingHom.ker φ.ring = I)
    (hst : φ.log.IsStrict) (e : c.pull i = d.pre φ) :
    c.IsReduction I i := by
  have := hc.iso
  have := hd.iso
  have sq : IsPullback i.hom d.geom c.geom (Sp.map φ.ring) :=
    .of_vert_isIso ⟨by rw [← geom_pull, e, geom_pre]⟩
  obtain ⟨h, h'⟩ := sq.closed_ker (.spec_of_surjective _ hs)
  refine ⟨(hc.strict.iff_pull _).mp ?_, h, ?_⟩
  · rw [e]
    exact hd.strict.pre hst
  · rw [h', Sp.ker_map, hk, ideal]

end IsReduction
end PLRingSh.Chart

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Deep.Crys

/-- An affine log PD base with specified closed reduction. -/
structure Base where
  B : PLRing.{0, 0}
  S : LogSch
  chart : LogSch.Chart B S
  affine : chart.IsAffine
  log : B.log.IsLog
  cancel : IsCancelMul B.M
  pd : MainPD B.A
  nil : IsNilpotent pd.π
  safe : ∃ n : ℕ, 0 < n ∧ (n : B.A) = 0
  S₀ : LogSch
  ι : S₀ ⟶ S
  red : chart.IsReduction pd.ideal ι

namespace Base

instance (a : Base) : Mono a.ι := a.red.mono

lemma strict (a : Base) : a.ι.IsStrict := a.red.strict

lemma isCancel (a : Base) : a.S.IsCancel := a.affine.strict.isCancel a.cancel

lemma nil' (a : Base) : a.pd.ideal ≤ nilradical a.B.A :=
  (Ideal.span_singleton_le_iff_mem ..).mpr (mem_nilradical.mpr a.nil)

/-- Morphism of such bases; includes the induced morphisms on schemes as data. -/
structure Hom (a b : Base) where
  scal : b.B.Hom a.B
  dp : b.pd.pd.IsDPMorphism a.pd.pd scal.ring
  hom : a.S ⟶ b.S
  pull : b.chart.pull hom = a.chart.pre scal
  sp : a.S₀ ⟶ b.S₀
  w : sp ≫ b.ι = a.ι ≫ hom

variable {a b c : Base}

@[ext] lemma Hom.ext {f g : Hom a b} (h : f.scal = g.scal) : f = g := by
  have : f.hom = g.hom := b.affine.hom_ext (by rw [f.pull, g.pull, h])
  have : f.sp = g.sp := (cancel_mono b.ι).mp (by rw [f.w, g.w, this])
  cases f; cases g; congr

instance : Category Base where
  Hom := Hom
  id a := {
    scal := .id _
    dp := a.pd.isDPMorphism (.id _)
    hom := 𝟙 _
    pull := a.chart.pull_id
    sp := 𝟙 _
    w := by simp
  }
  comp f g := {
    scal := f.scal.comp g.scal
    dp := f.dp.comp _ g.dp
    hom := f.hom ≫ g.hom
    pull := by rw [PLRingSh.Chart.pull_comp, g.pull, PLRingSh.Chart.pre_pull, f.pull]; rfl
    sp := f.sp ≫ g.sp
    w := by rw [Category.assoc, g.w, ←Category.assoc, f.w, Category.assoc]
  }
  id_comp f := by apply Hom.ext; exact PLRing.Hom.id_comp f.scal
  comp_id f := by apply Hom.ext; exact PLRing.Hom.comp_id f.scal
  assoc f g h := by apply Hom.ext; exact PLRing.Hom.comp_assoc f.scal g.scal h.scal

attribute [reassoc (attr := simp)] Hom.w

@[simp] lemma id_scal (a : Base) : (𝟙 a : a ⟶ a).scal = .id _ := rfl
@[simp] lemma id_hom (a : Base) : (𝟙 a : a ⟶ a).hom = 𝟙 _ := rfl
@[simp] lemma id_sp (a : Base) : (𝟙 a : a ⟶ a).sp = 𝟙 _ := rfl

@[simp] lemma comp_scal (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).scal = f.scal.comp g.scal := rfl
@[simp] lemma comp_hom (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).hom = f.hom ≫ g.hom := rfl
@[simp] lemma comp_sp (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).sp = f.sp ≫ g.sp := rfl

lemma Hom.pull_sp (f : a ⟶ b) :
    (b.chart.pull b.ι).pull f.sp = (a.chart.pull a.ι).pre f.scal := by
  rw [← PLRingSh.Chart.pull_comp, f.w, PLRingSh.Chart.pull_comp, f.pull, PLRingSh.Chart.pre_pull]

section

variable (φ : b.B.Hom a.B) (dp : b.pd.pd.IsDPMorphism a.pd.pd φ.ring)

def homMk (f : a.S ⟶ b.S) (e : b.chart.pull f = a.chart.pre φ)
    (dp : b.pd.pd.IsDPMorphism a.pd.pd φ.ring) : a ⟶ b :=
  have h := b.red.exists_lift (a.ι ≫ f) (by
    rw [PLRingSh.Chart.pull_comp, e, PLRingSh.Chart.pre_pull, PLRingSh.Chart.ideal_pre]
    exact bot_unique ((PLRingSh.Chart.ideal_mono _ dp.ideal_comp).trans
      (le_of_eq a.red.ideal_reduced)))
  ⟨φ, dp, f, e, h.choose, h.choose_spec⟩

@[simp] lemma homMk_scal (f : a.S ⟶ b.S) (e) : (homMk φ f e dp).scal = φ := rfl
@[simp] lemma homMk_hom (f : a.S ⟶ b.S) (e) : (homMk φ f e dp).hom = f := rfl

def ofScal : a ⟶ b := homMk φ _ (b.affine.pull_lift (a.chart.pre φ)) dp

@[simp] lemma ofScal_scal : (ofScal φ dp).scal = φ := rfl

end

@[implicit_reducible]
def standard (B : PLRing.{0, 0}) (hl : B.log.IsLog) (hc : IsCancelMul B.M) (P : MainPD B.A)
    (hn : IsNilpotent P.π) (hs : ∃ n : ℕ, 0 < n ∧ (n : B.A) = 0) : Base where
  B := B
  S := LogSch.affine B
  chart := LogSch.affineChart B
  affine := LogSch.affineChart_isAffine B
  log := hl
  cancel := hc
  pd := P
  nil := hn
  safe := hs
  S₀ := LogSch.affine (B.log.push (Ideal.Quotient.mk P.ideal)).bundle
  ι := LogSch.affineMap (B.log.pushHom (Ideal.Quotient.mk P.ideal)).bundle
  red := .of_affine (LogSch.affineChart_isAffine B) (LogSch.affineChart_isAffine _)
    (φ := (B.log.pushHom (Ideal.Quotient.mk P.ideal)).bundle)
    Ideal.Quotient.mk_surjective Ideal.mk_ker (Prelog.pushHom_strict ..)
    (LogSch.pull_affineMap _)

end Base

/-- Base data for ordinary de Rham, including a choice of the quotient map. -/
structure Data (R k : Type) [CommRing R] [CommRing k] where
  pd : MainPD R
  nil : IsNilpotent pd.π
  safe : ∃ n : ℕ, 0 < n ∧ (n : R) = 0
  red : R →+* k
  surj : Function.Surjective red
  ker : RingHom.ker red = pd.ideal

namespace Data

open LogSch

variable {R R' k k' : Type} [CommRing R] [CommRing R'] [CommRing k] [CommRing k']
    (a : Data R k) (b : Data R' k')

@[implicit_reducible]
def base : Base where
  B := (Prelog.units R).bundle
  S := units (Sp R)
  chart := unitsChart R
  affine := unitsChart_isAffine R
  log := Prelog.units_isLog R
  cancel := inferInstanceAs (IsCancelMul Rˣ)
  pd := a.pd
  nil := a.nil
  safe := a.safe
  S₀ := units (Sp k)
  ι := unitsMap (Sp.map a.red)
  red := .of_affine (unitsChart_isAffine R) (unitsChart_isAffine k)
    (φ := (Prelog.unitsMap a.red).bundle)
    a.surj a.ker (Prelog.unitsMap_strict _) (Hom.pull_unitsChart _)

def map (φ : R →+* R') (dp : a.pd.pd.IsDPMorphism b.pd.pd φ)
    (ψ : k →+* k') (e : ψ.comp a.red = b.red.comp φ) :
    b.base ⟶ a.base where
  scal := (Prelog.unitsMap φ).bundle
  dp := dp
  hom := unitsMap (Sp.map φ)
  pull := Hom.pull_unitsChart _
  sp := unitsMap (Sp.map ψ)
  w := by
    change _ ≫ unitsMap _ = unitsMap _ ≫ _
    rw [← unitsMap_comp, ← unitsMap_comp, ← Sp.map_comp, e, Sp.map_comp]

section

variable (φ : R →+* R') (dp : a.pd.pd.IsDPMorphism b.pd.pd φ)
    (ψ : k →+* k') (e : ψ.comp a.red = b.red.comp φ)

@[simp] lemma map_scal : (a.map b φ dp ψ e).scal = (Prelog.unitsMap φ).bundle := rfl
@[simp] lemma map_hom : (a.map b φ dp ψ e).hom = unitsMap (Sp.map φ) := rfl
@[simp] lemma map_sp : (a.map b φ dp ψ e).sp = unitsMap (Sp.map ψ) := rfl

end

def fine (R : Type) [CommRing R] (hs : ∃ n : ℕ, 0 < n ∧ (n : R) = 0) : Data R R where
  pd := 0
  nil := IsNilpotent.zero
  safe := hs
  red := RingHom.id _
  surj := Function.surjective_id
  ker := by ext; simp [MainPD.ideal, RingHom.mem_ker]

end Data

end OAI.NumberTheory.Transcendence.Deep.Crys
