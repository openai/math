module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.OmegaEval
public import OAI.NumberTheory.Transcendence.Deep.Absolute.BasicU
public import OAI.NumberTheory.Transcendence.Deep.Frob.Scheme
public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import OAI.NumberTheory.Transcendence.Geo.Topos.SubcomplexDiagram

/-!
# Applying tray comparison

* `DiffCoeffs.AllowsBase`: `toTrunc` is stupid truncation for fine base;
  wrappers `basic`, `basicFull` for U comparison over a ring.
* `PLRingSh.Chart.fam_allows`: over any charted log base scheme,
  a diagram of families (with cancellative logs) fits `AllowsBase`.
  For affine base and good coordinates, also `GoodBase`.

Nothing here changes the complexes used for de Rham cohomology:
the underlying objects, maps, scalar actions are definally the usual ones.

As in `OmegaEval`, for coarse comparison in crystalline applications,
use U of the residue, mapped by `coarse` into Ω.plus.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory Function

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp

universe u v w z
variable {J I : Type*} [Category* J] [Category* I]
variable {L L' : ℕ∞} {l : ℕ}

/-! ## Stupid truncation -/

lemma Tray.Frame.At.isLE {T : Tray.Frame} (h : T.At l) :
    T.cx.IsLE (l - 1) := by
  intro i hi
  have z (x : T.Piece i) : x = 0 :=
    GA.Piece.ext (h.eq_zero le_rfl (T.deg_F_of_le (by omega) x.property))
  exact ⟨fun x y => (z x).trans (z y).symm⟩

lemma Tray.Frame.toCut_cut (T : Tray.Frame) (l : ℕ) :
    (T.toCut l).cx.comp (T.cx.cut l).ι = 0 :=
  Cx.Hom.ext fun i x => by
    by_cases hi : i < l
    · rw [(Cx.cut.isGE i hi).elim x 0, map_zero, map_zero]
    · exact ((T.cut_level (l : ℕ∞)).isLE i (by omega)).elim ..

namespace TraySh

variable {X : Site} {T : TraySh X}

lemma At.isLE (h : T.At l) : T.cdga.cx.IsLE (l - 1) :=
  fun x => (h x).isLE

lemma At.bounded (h : T.At l) : T.cdga.cx.Bounded :=
  ⟨⟨0, fun x => (T.stalk x).isGE_zero (T.stalk x).nonneg⟩, ⟨_, h.isLE⟩⟩

lemma toTrunc_cut (T : TraySh X) (l : ℕ) :
    (T.toTrunc l).cdga.cxHom.comp (T.cdga.cx.cut l).ι = 0 :=
  CxSh.Hom.ext fun x => (T.stalk x).toCut_cut l

end TraySh

namespace TrayCoeffs

variable {X : Sites J}

lemma toTrunc_cut (T : TrayCoeffs X) (l : ℕ) :
    (T.toTrunc l).cdga.cxHom.comp (T.cdga.cx.cut l).ι = 0 :=
  Coeffs.Hom.ext fun i => (T.obj i).toTrunc_cut l

end TrayCoeffs

variable {B : PLRing.{u, u}}

namespace Diff.AllowsBase

variable {P : PLRing.{v, v}} {D : Diff P.log} {c : B.Hom P}
    (h : D.AllowsBase c) (d : PDBase B)

lemma at_iff (hf : d.π = 0) :
    (h.tray d).At l ↔ D.cdga.cx.IsLE (l - 1) := by
  refine ⟨fun ha => ha.isLE, fun hb => ((h.tray d).at_coe l).mpr ?_⟩
  rw [h.fine_F d hf]
  apply bot_unique
  change D.cdga.stupid l ≤ ⊥
  exact D.cdga.stupid_le.mpr fun j hj x hx =>
    congrArg GA.Piece.val ((hb j (by omega)).elim ⟨x, hx⟩ 0)

lemma toTrunc_low (hf : d.π = 0) {i : ℤ} (hi : i < l) :
    Bijective (((h.tray d).toTrunc l).cx.f i) := by
  have ht := (h.tray d).toTrunc_isTrunc (l : ℕ∞)
  refine ⟨?_, ht.component_surjective i⟩
  intro x y e
  apply GA.Piece.ext
  have k := ht.eq.mp (congrArg GA.Piece.val e)
  rw [Tray.Frame.EF_coe, h.fine_F d hf] at k
  exact sub_eq_zero.mp
    (((D.cdga_graded.stupid_piece (sub_mem x.property y.property)).mp k).resolve_left hi.not_ge)

end Diff.AllowsBase

lemma Cx.Hom.qisoLE_cut {X Y : Cx} (f : X ⟶ₖ Y) {n : ℤ} (hy : Y.IsLE (n - 1))
    (h : ∀ i, i < n → Bijective (f.f i)) :
    f.QisoLE (n - 2) := by
  let g := (X.cut n).desc f (fun i x hx => by
    by_cases hi : n ≤ i
    · exact (hy _ (by omega)).elim ..
    · rw [hx hi, map_zero])
  have hg : g.Qiso := by
    apply qiso_of_bijective
    intro i
    by_cases hi : i < n
    · exact ((cut.π_bijective (X := X) hi).of_comp_iff (g.f i)).mp (h i hi)
    · have h' : n - 1 < i := by omega
      exact bijective_of_subsingletons _ (cut.quot_isLE _ h') (hy _ h')
  exact (hg.qisoLE _).comp (f := (X.cut n).π)
    (fun _ _ => cut.π_H_bijective (by omega))

namespace DiffSh.AllowsBase

variable {X : Site} {P : PLRingSh.{_, v, v} X} {D : DiffSh P.log} {c : PLRingSh.Chart B P}
variable (h : D.AllowsBase c) (d : PDBase B)

lemma at_iff (hf : d.π = 0) :
    (h.tray d).At l ↔ D.cdga.cx.IsLE (l - 1) :=
  forall_congr' fun x => (h x).at_iff d hf

lemma toTrunc_low (hf : d.π = 0) {i : ℤ} (hi : i < l) (x) :
    Bijective ((((h.tray d).toTrunc l).cdga.cxHom.app x).f i) :=
  (h x).toTrunc_low d hf hi

lemma toTrunc_qisoLE (hf : d.π = 0) (l : ℕ) :
    ((h.tray d).toTrunc l).cdga.cxHom.QisoLE (l - 2) :=
  fun x => Cx.Hom.qisoLE_cut _ (((h.tray d).trunc_level (l : ℕ∞)).isLE x)
    (fun _ hi => h.toTrunc_low d hf hi x)

end DiffSh.AllowsBase

namespace DiffCoeffs.AllowsBase

variable {X : Sites J} {P : PLRingCoeffs.{_, v, v} X} {D : DiffCoeffs P}
variable {c : PLRingCoeffs.Chart B P} (h : D.AllowsBase c) (d : PDBase B)

lemma at_iff (hf : d.π = 0) :
    (h.tray d).At l ↔ ∀ i, (D.cdga.cx.obj i).IsLE (l - 1) :=
  forall_congr' fun i => (h i).at_iff d hf

lemma toTrunc_low (hf : d.π = 0) {n : ℤ} (hn : n < l) (i x) :
    Bijective (((((h.tray d).toTrunc l).cdga.cxHom.app i).app x).f n) :=
  (h i).toTrunc_low d hf hn x

lemma toTrunc_qisoLE (hf : d.π = 0) (l : ℕ) (i) :
    (((h.tray d).toTrunc l).cdga.cxHom.app i).QisoLE (l - 2) :=
  (h i).toTrunc_qisoLE d hf l

end DiffCoeffs.AllowsBase

/-! ## Basic comparison -/

namespace DiffCoeffs.AllowsBase

variable {X : Sites J} {Y : Sites J}
variable {R : Type u} [CommRing R]

section
variable {P : PLRingCoeffs.{_, v, v} X} {D : DiffCoeffs P}
variable {c : PLRingCoeffs.Chart (Prelog.units R).bundle P} (h : D.AllowsBase c)

/-- Ω with trivial PD ideal. -/
abbrev baseTray : TrayCoeffs X := h.tray (.basic R)

abbrev baseChart : TrayCoeffs.Chart (PDBase.basic R).tray h.baseTray := h.base (.basic R)

/-- Comparison into truncated Ω. -/
abbrev basic (L : ℕ∞) : (c.UB L).Hom (h.baseTray.trunc L) :=
  h.fine (.basic R) rfl L

/-- Comparison into Ω when bounded. -/
abbrev basicFull (ha : h.baseTray.At L) : (c.UB L).Hom h.baseTray :=
  h.fineFull (.basic R) rfl ha

lemma basic_scal (L : ℕ∞) :
    (c.valid_basic.base L).scal.Maps (h.baseChart.post (h.baseTray.toTrunc L)).scal
      (.id _) (h.basic L).cdga.arrow :=
  h.fine_scal _ rfl

variable (ha : h.baseTray.At L)

lemma basicFull_scal :
    (c.valid_basic.base L).scal.Maps h.baseChart.scal (.id _) (h.basicFull ha).cdga.arrow :=
  h.fineFull_scal _ rfl ha

lemma basicFull_trunc :
    (h.basicFull ha).post (h.baseTray.toTrunc L) = h.basic L :=
  h.fineFull_trunc _ rfl ha

lemma baseTray_at :
    h.baseTray.At l ↔ ∀ i, (D.cdga.cx.obj i).IsLE (l - 1) :=
  h.at_iff _ rfl

variable {R' : Type w} [CommRing R']
variable {Q : PLRingCoeffs.{_, z, z} Y} {E : DiffCoeffs Q}
variable {c' : PLRingCoeffs.Chart (Prelog.units R').bundle Q} (k : E.AllowsBase c')
variable (le : L' ≤ L) (φ : R →+* R') {f : Y.Map X}
variable {p : PLRingCoeffs.Map f P Q} (hp : D.Allows E p)
variable (s : c.post p = c'.pre (Prelog.unitsMap φ).bundle)

abbrev baseMap (s : c.post p = c'.pre (Prelog.unitsMap φ).bundle) :
    TrayCoeffs.Map f h.baseTray k.baseTray :=
  h.map _ k _ (PDBase.basic_map φ) hp s

lemma baseMap_cdga :
    (h.baseMap k φ hp s).cdga = hp.map := rfl

lemma baseMap_scal :
    h.baseChart.scal.Maps k.baseChart.scal φ (h.baseMap k φ hp s).cdga.arrow :=
  h.map_scal ..

lemma basic_nat :
    ((h.baseMap k φ hp s).truncMap le).pre (h.basic L) =
      (c.UBmap c' le φ p s).post (k.basic L') :=
  h.fine_nat _ rfl _ _ _ _ _ _ rfl

lemma basicFull_nat (ka : k.baseTray.At L') :
    (h.baseMap k φ hp s).pre (h.basicFull ha) =
      (c.UBmap c' le φ p s).post (k.basicFull ka) :=
  h.fineFull_nat _ rfl ha _ _ _ _ _ _ rfl ka

variable (G : I ⥤ J)

lemma basic_reindex :
    (h.basic L).reindex G = (h.reindex G).basic L := h.reindex_fine ..

lemma basicFull_reindex :
    (h.basicFull ha).reindex G = (h.reindex G).basicFull (ha.reindex G) :=
  h.reindex_fineFull ..

end

variable {P : PLRingCoeffs.{_, u, u} X} {D : DiffCoeffs P}
variable {c : PLRingCoeffs.Chart (Prelog.units R).bundle P} (h : D.AllowsBase c)
variable [Tray.Poincare.{u}]

lemma basic_fq (good : D.GoodBase c) (safe : (PDBase.basic R).tray.Safe L) :
    (h.basic L).FQ :=
  h.fine_fq _ rfl good safe

lemma basicFull_fq (ha : h.baseTray.At L) (good : D.GoodBase c)
    (safe : (PDBase.basic R).tray.Safe L) :
    (h.basicFull ha).FQ :=
  h.fineFull_fq _ rfl ha good safe

end DiffCoeffs.AllowsBase

/-! ## Log schemes -/

section

open LogFam
variable {S T : LogSch} {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T}

namespace PLRingSh.Chart

variable (c : LogSch.Chart B S)

/-- A chart on the base always gives AllowsBase, if the total log is integral. -/
lemma pull_allows (Z : LogFam S) (hz : Z.total.IsCancel) :
    Z.diff.AllowsBase (c.pull Z.π) :=
  fun x => (Diff.allowsBase_rel (Z.π.stalkMap x) (Z.total.isLog x) (hz x)).pre (c.stalk _)

/-- GoodBase as soon as the chart is étale on stalks and the family has coordinates. -/
lemma pull_good (hs : S.IsCancel) (hc : ∀ x, PLRing.Hom.IsEt.{0} (c.stalk x))
    {Z : LogFam S} (hz : Z.π.HasCoord) :
    Z.diff.GoodBase (c.pull Z.π) :=
  fun x => (Diff.goodBase_rel (Z.π.stalkMap x) (Z.total.isLog x)
    (hz.cancel x) (hz.stalk x)).pre (hc _) (hs _)

lemma fam_allows (X : J ⥤ LogFam S) (hx : ∀ i, (X.obj i).total.IsCancel) :
    (diffs X).AllowsBase (c.fam X) :=
  fun i => c.pull_allows (X.obj i) (hx i)

lemma fam_good (hs : S.IsCancel) (hc : ∀ x, PLRing.Hom.IsEt.{0} (c.stalk x))
    (hx : ∀ i, (X.obj i).π.HasCoord) :
    (diffs X).GoodBase (c.fam X) :=
  fun i => c.pull_good hs hc (hx i)

variable {A : PLRing.{0, 0}} {b : LogSch.Chart A S}

lemma IsAffine.pull_good (hc : b.IsAffine) (ha : IsCancelMul A.M) {Z : LogFam S}
    (hz : Z.π.HasCoord) :
    Z.diff.GoodBase (b.pull Z.π) :=
  b.pull_good (hc.strict.isCancel ha) hc.isEt hz

lemma IsAffine.fam_good (hc : b.IsAffine) (ha : IsCancelMul A.M)
    (hx : ∀ i, (X.obj i).π.HasCoord) :
    (diffs X).GoodBase (b.fam X) :=
  b.fam_good (hc.strict.isCancel ha) hc.isEt hx

end PLRingSh.Chart

lemma LogSch.unitsChart_fam_good {R : Type} [CommRing R]
    {X : J ⥤ LogFam (units (AlgebraicGeometry.Sp R))} (hx : ∀ i, (X.obj i).π.HasCoord) :
    (diffs X).GoodBase ((unitsChart R).fam X) :=
  (unitsChart_isAffine R).fam_good (PDBase.basic R).cancel hx

namespace DiffCoeffs.AllowsBase

variable {C : PLRing.{w, w}} {c : LogSch.Chart B S} {c' : LogSch.Chart C T}
variable (h : (diffs X).AllowsBase (c.fam X)) (d : PDBase B)

/-- Scalars are the de Rham scalars. -/
lemma fam_scal : (h.base d).scal = constMap X c.sections.ring := rfl

variable (k : (diffs Y).AllowsBase (c'.fam Y)) (e : PDBase C)
variable {g : T ⟶ S} {φ : B.Hom C} (m : d.Map e φ)
variable (w : c.pull g = c'.pre φ) (η : DMap Y X g)

/-- Map of trays lifting a map of families. -/
abbrev famMap (w : c.pull g = c'.pre φ) (η : DMap Y X g) :
    TrayCoeffs.Map η.sitesMap (h.tray d) (k.tray e) :=
  h.map d k e m η.allows (PLRingSh.Chart.fam_nat w η)

lemma famMap_cdga :
    (h.famMap d k e m w η).cdga = η.formsMap := rfl

lemma famMap_cx :
    (h.famMap d k e m w η).cdga.cx = η.coeffArrow := rfl

end DiffCoeffs.AllowsBase
end

end OAI.NumberTheory.Transcendence
