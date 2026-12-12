module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.SchemeU
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PinBC
public import OAI.NumberTheory.Transcendence.Geo.QC.Comparison
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC
import OAI.NumberTheory.Transcendence.Geo.Along.RBC
import OAI.NumberTheory.Transcendence.Geo.Along.HBC
import Mathlib.Algebra.Category.Ring.EqualizerPushout

/-!
# Finiteness and localization for U on finite-type schemes

We reduce to the cohomology sheaves of the associated graded.
They are coherent: in an affine, use the one-point site, with coefficients
the affine coordinate ring, to provide a module model for the sheaf.
This works in spite of the lack of section-level control of U itself,
which is defined primarily on stalks.
-/

open CategoryTheory AlgebraicGeometry Topology Function
noncomputable section

namespace OAI.NumberTheory.Transcendence
variable {A B : Type} [CommRing A] [CommRing B]

/-! ## Localization geometry -/

private lemma localFF [IsLocalRing A] [IsLocalRing B] (σ : A →+* B)
    [IsLocalHom σ] (h : σ.Flat) : σ.FaithfullyFlat := by
  let := σ.toAlgebra
  have : Module.Flat A B := h
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom σ›
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

public lemma isIso_stalkMap_of_flat_mono {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Flat f] [Mono f] (x : X) : IsIso (f.stalkMap x) := by
  have : Mono (Spec.map (f.stalkMap x)) :=
    mono_of_mono_fac (Scheme.SpecMap_stalkMap_fromSpecStalk f)
  have : Epi (f.stalkMap x) := by
    constructor
    intro Z a b e
    apply Spec.map_injective
    rw [← cancel_mono (Spec.map (f.stalkMap x)), ← Spec.map_comp, ← Spec.map_comp, e]
  exact isIso_of_regularMono_of_epi _
    (CommRingCat.isRegularMono_of_faithfullyFlat _ (localFF _ (Flat.stalkMap f x))).regularMono.some

-- As in Deep/ProjectiveLine/SmoothGeneric
public lemma Pin.Loc.mono {σ : A →+* B} (hl : Pin.Loc σ) : Mono (Sp.map σ) := by
  obtain ⟨M, h⟩ := hl
  let := σ.toAlgebra
  have : IsLocalization M B := h
  change Mono (Sp.map (algebraMap A B))
  constructor
  intro X u v e
  apply Scheme.Hom.ext_spCoord
  apply DFunLike.congr_fun
  apply IsLocalization.ringHom_ext M
  apply RingHom.ext; intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, ← Scheme.Hom.spCoord_comp_map,
      ← Scheme.Hom.spCoord_comp_map, e]

public lemma Pin.Loc.pull {σ : A →+* B} (hl : Pin.Loc σ)
    {X Y : Scheme.{0}} {p : Y ⟶ X} {f : X ⟶ Sp A} {g : Y ⟶ Sp B}
    (h : IsPullback p g f (Sp.map σ)) : Flat p ∧ Mono p :=
  ⟨MorphismProperty.of_isPullback (P := @Flat) h.flip (Flat.SpecMap_iff.mpr hl.flat),
    h.mono_fst_of_mono hl.mono⟩

/-! ## Restriction to an open immersion -/

namespace ModSh.Models

section
variable {A : Type*} [CommRing A] {S T : Type*} [CommRing S] [CommRing T]
  {D E F : Type*} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
  [Module A D] [Module S E] [Module T F] {τ : S →+* T}

private lemma through (hr : Bijective τ) (e : E →ₛₗ[τ] F) (he : Bijective e)
    {σ : A →+* T} (g : D →ₛₗ[σ] F) :
    ∃ (ρ : A →+* S) (f : D →ₛₗ[ρ] E), (∀ a, τ (ρ a) = σ a) ∧ ∀ d, e (f d) = g d := by
  let ρ := (RingEquiv.ofBijective τ hr).symm.toRingHom.comp σ
  have h a : τ (ρ a) = σ a := (RingEquiv.ofBijective τ hr).apply_symm_apply _
  choose f hf using fun d => he.2 (g d)
  exact ⟨ρ, ⟨⟨f, fun _ _ => he.1 (by rw [map_add, hf, hf, hf, map_add])⟩,
    fun a d => he.1 (by change e (f _) = e (_ • f d); rw [hf, e.map_smulₛₗ, hf, h, g.map_smulₛₗ])⟩,
    h, hf⟩

private lemma reflect (hr : Bijective τ) (e : E →ₛₗ[τ] F) (he : Bijective e)
    {σ : A →+* T} {g : D → F} (hg : IsBC σ g)
    {ρ : A →+* S} {f : D → E} (h : ∀ a, τ (ρ a) = σ a) (k : ∀ d, e (f d) = g d) :
    IsBC ρ f := by
  obtain ⟨ι, j, hi, hj⟩ := through hr e he (LinearMap.id (M := F) (R := T))
  have hi' : Bijective ι := ⟨LeftInverse.injective hi, fun s => ⟨τ s, hr.1 (hi _)⟩⟩
  have hj' : Bijective j := ⟨LeftInverse.injective hj, fun y => ⟨e y, he.1 (hj _)⟩⟩
  exact ((IsBC.of_bijective j hi'.2 hj').comp hg).congr
    (RingHom.ext fun a => hr.1 ((hi _).trans (h a).symm))
    (fun d => he.1 ((hj _).trans (k d).symm))

end

open TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(Y, X)}
    {U : Opens X} {V : Opens Y} {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
    {φ : RingSh.Map (TopSite.map f) R S} {M : ModSh R} {N : ModSh S}

public lemma descend
    (p : ModSh.Map φ M N) (hf : IsLocalHomeomorph f)
    (hk : Set.BijOn f V U) (hr : ∀ y ∈ V, Bijective (φ y)) (hp : ∀ y ∈ V, Bijective (p y))
    {A D : Type*} [CommRing A] [AddCommGroup D] [Module A D]
    {σ : A →+* S.Sec V} {g : D →ₛₗ[σ] N.Sec V} (hg : N.Models V σ g) :
    ∃ (ρ : A →+* R.Sec U) (q : D →ₛₗ[ρ] M.Sec U), M.Models U ρ q := by
  have e : V ≤ Opens.comap f U := hk.mapsTo
  let K : Sh.Piece (TopSite.map f) ((TopSite X).yon U) ((TopSite Y).yon V) :=
    .chart (TopSite.secLE e)
  have sl := K.isSlice_of_local hf (K.chart_bijective hk)
  have bs : Bijective (φ.appLE e) := sl.bijective_actHom φ.good (fun y t => hr y t.1)
  have bm : Bijective (p.appLE e) := sl.bijective_actHom p.good (fun y t => hp y t.1)
  obtain ⟨ρ, q, h, k⟩ := through bs _ bm g
  refine ⟨ρ, q, ⟨?_⟩⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hk.surjOn hx.1
  exact reflect (hr y hy) _ (hp y hy) (hg.bc y ⟨hy⟩)
    (fun a => congrArg (S.germ V y ⟨hy⟩) (h a))
    (fun d => congrArg (N.germ V y ⟨hy⟩) (k d))

end ModSh.Models

/-! ## Sections -/

public lemma RingSh.isUnit_sections_iff {X : Type} [TopologicalSpace X]
    {R : RingSh (TopSite X)} (s : R.Sections) :
    IsUnit s ↔ ∀ x, IsUnit (s x ()) := by
  refine ⟨fun h x => h.map (R.evalSections x), fun h => ?_⟩
  let u : (∀ x, R x)ˣ := ⟨fun x => s x (), fun x => ↑(h x).unit⁻¹,
    funext fun x => (h x).unit.mul_inv, funext fun x => (h x).unit.inv_mul⟩
  have reg (x : X) : R.sheets.RegAt x ↑u := s.isGlobal.regAt x
  exact isUnit_iff_exists_inv.mpr
    ⟨R.sheets.mkGlobal ↑u⁻¹ (Sheets.global_of_regAt fun x => (reg x).units_inv),
      by ext x; exact congrFun u.mul_inv x⟩

variable {X Y : Scheme.{0}}

/-- As for flatness. -/
public lemma finiteType_spSec (f : X ⟶ Sp A)
    [LocallyOfFiniteType f] {U} (hU : IsAffineOpen U) : (f.spSec U).FiniteType := by
  have e : f.spSec U = (X.secEquiv U).toRingHom.comp
      ((f.appLE ⊤ U le_top).hom.comp Sp.global.toRingHom) :=
    RingHom.ext (f.spSec_eq U)
  rw [e]
  exact (RingHom.FiniteType.of_surjective _ (X.secEquiv U).surjective).comp
    ((f.finiteType_appLE (isAffineOpen_top _) hU _).comp
      (.of_surjective _ Sp.global.surjective))

public lemma finiteType_spSections (f : X ⟶ Sp A)
    [LocallyOfFiniteType f] [IsAffine X] : f.spSections.FiniteType := by
  let e := RingEquiv.ofBijective (X.𝒪.toSec ⊤) Pin.sec_all
  have : f.spSections = e.symm.toRingHom.comp (f.spSec ⊤) :=
    RingHom.ext fun a => (e.symm_apply_apply _).symm
  rw [this]
  exact (RingHom.FiniteType.of_surjective _ e.symm.surjective).comp
    (finiteType_spSec f (isAffineOpen_top X))

namespace PLRingSh.Chart

open Pin

variable (c : LogSch.Chart (Prelog.units A).bundle (LogSch.units X))

private abbrev UX (X : Scheme) := LogSch.units X

private def π (c : LogSch.Chart (Prelog.units A).bundle (LogSch.units X)) :
    X ⟶ Sp A := c.geom

private lemma sections_eq : c.sections.ring = (π c).spSections := by
  ext a x
  erw [Scheme.Hom.spSections_apply, Scheme.Hom.spStalk_apply, π, spCoord_geom]; rfl

private lemma id_loc : Loc (.id A) := Loc.of_bijective bijective_id

variable [Tray.U.GrFinite.{0, 0, 0}] [Tray.U.GrLocality.{0, 0, 0, 0, 0}]

private lemma model [AlgebraicGeometry.IsAffine X] [LocallyOfFiniteType (π c)] [IsNoetherianRing A]
    (L i : ℕ) (n : ℤ) :
    ∃ (R : Type) (_ : CommRing R) (D : Type) (_ : AddCommGroup D) (_ : Module R D)
       (_ : Module.FinitePresentation R D)
       (σ : R →+* (LogSch.units X).X.𝒪.Sec ⊤)
       (g : D →ₛₗ[σ] (c.uGrMod L i n).Sec ⊤),
      (c.uGrMod L i n).Models ⊤ σ g := by
  let : AlgebraicGeometry.IsAffine (LogSch.units X).X := ‹AlgebraicGeometry.IsAffine X›
  let P := (UX X).PL.pin
  let p := (UX X).PL.fromPin
  have l : Loc (overSec (X := X) p.ring) := id_loc
  have h := models (X := X) p.ring _ (c.pin.u_isPull c L (.id A) p rfl id_loc.et
    (loc_stalk _ l) (.of_trivial _ (fun x m => m.isUnit)) i n)
  refine ⟨P.A pt, _, c.pin.uGrMod L i n pt, _, _, ?_, _, _, h⟩
  have ft : (c.pin.stalk pt).ring.FiniteType := by
    change c.sections.ring.FiniteType
    rw [sections_eq]
    exact finiteType_spSections _
  have : IsNoetherianRing (P.A pt) := by
    let := (c.pin.stalk pt).ring.toAlgebra
    have : Algebra.FiniteType A (P.A pt) := ft
    exact Algebra.FiniteType.isNoetherianRing A _
  have := c.pin.uGrMod_finite L pt ft
    (fun (m : (UX X).log.Sections) =>
      (RingSh.isUnit_sections_iff (R := X.𝒪) _).mpr (fun x => (m x ()).isUnit)) i n
  apply Module.finitePresentation_of_finite

omit [Tray.U.GrFinite] in
private lemma pulls
    (d : LogSch.Chart (Prelog.units B).bundle (LogSch.units Y))
    {σ : A →+* B} (l : Loc σ)
    (f : LogSch.units Y ⟶ LogSch.units X)
    [Flat f.hom] [Mono f.hom]
    (h : c.post f.pl = d.pre (Prelog.unitsMap σ).bundle) (L i : ℕ) (n : ℤ) :
    (c.uGrHomology L i n).IsPull (d.uGrHomology L i n) f.hom.map𝒪
      (((c.uMap d L σ f.pl h).gr i).H n).hom := by
  exact c.u_isPull d L σ f.pl h l.et (fun y =>
    Loc.of_bijective ((ConcreteCategory.isIso_iff_bijective (f.hom.stalkMap y)).mp
      (isIso_stalkMap_of_flat_mono f.hom y)))
    (LogSch.strict_from_units f) i n

private lemma fp [LocallyOfFiniteType (π c)] [IsNoetherianRing A]
    (L i : ℕ) (n : ℤ) : (c.uGrMod L i n).FP := by
  intro x
  obtain ⟨U, hU, hx, -⟩ := ModSh.exists_affine (x := x) Filter.univ_mem
  let f := LogSch.unitsMap U.ι
  let d := c.pull f
  have : LocallyOfFiniteType (π d) := by
    erw [π, geom_pull]
    change LocallyOfFiniteType (U.ι ≫ π c)
    infer_instance
  have : AlgebraicGeometry.IsAffine U := hU
  obtain ⟨_, _, _, _, _, _, _, _, m⟩ := model d L i n
  have : IsOpenImmersion f.hom := inferInstanceAs (IsOpenImmersion U.ι)
  have hb := pulls c d id_loc f rfl L i n
  have hr y : Bijective (f.hom.map𝒪 y) :=
    ConcreteCategory.bijective_of_isIso (f.hom.stalkMap y)
  obtain ⟨_, _, m'⟩ := ModSh.Models.descend (U := U) (V := ⊤) hb.isMap.map
    f.hom.isOpenEmbedding.isLocalHomeomorph
    ⟨fun y _ => y.2, f.hom.isOpenEmbedding.injective.injOn, fun y hy => ⟨⟨y, hy⟩, trivial, rfl⟩⟩
    (fun y _ => hr y) (fun y _ => (hb y).bijective (hr y)) m
  exact m'.fpAt hx

variable [LocallyOfFiniteType (π c)] [IsNoetherianRing A]

attribute [local instance] uScalar
attribute [local irreducible] TraySh.U TraySh.U.map CxSh.god CxSh.sectionCx CxSh.Arrow.rg

private lemma finite [QC.CohFinite.{0}] [IsProjective (π c)] (L : ℕ) :
    (c.u L).cdga.cx.Rsections.IsHFinite A := by
  have p : QC.FiniteFor.{0} (π c).spSections ModSh.FP := QC.CohFinite.projective (π c)
  rw [← sections_eq] at p
  exact c.u_finite L (fun i n => p.module (fp c L i n))

private lemma loc [CompactSpace X] [QuasiSeparatedSpace X]
    (d : LogSch.Chart (Prelog.units B).bundle (LogSch.units Y))
    {σ : A →+* B} (l : Loc σ)
    (f : LogSch.units Y ⟶ LogSch.units X)
    (cart : IsPullback f.hom (π d) (π c) (Sp.map σ))
    (h : c.post f.pl = d.pre (Prelog.unitsMap σ).bundle) (L : ℕ) :
    (c.uMap d L σ f.pl h).cdga.cx.rg.HBC σ := by
  obtain ⟨_, _⟩ := l.pull cart
  let : CompactSpace (LogSch.units X).X := ‹CompactSpace X›
  let : QuasiSeparatedSpace (LogSch.units X).X := ‹QuasiSeparatedSpace X›
  have cmp := QC.flatBC.{0, 0} cart l.flat
  rw [← sections_eq c, ← sections_eq d] at cmp
  refine (c.u_hbc d L σ f.pl h l.flat (fun i n => ?_)).1
  have hb := pulls c d l f h L i n
  exact cmp.module hb.isMap.map (fp c L i n).qc hb.map_isBC

end PLRingSh.Chart

namespace Deep.SchemeU

/-! ## Diagrams -/

attribute [local instance] action
attribute [local irreducible] TraySh.U TraySh.U.map CxSh.god CxSh.sectionCx CxSh.Arrow.rg

open PLRingSh.Chart

variable {J : Type} [SmallCategory J]

private abbrev vertex (M : J ⥤ SchFT A) (i) :
    LogSch.Chart (Prelog.units A).bundle (LogSch.units (M.obj i).X) :=
  (chart M).app i

private lemma π_vertex (M : J ⥤ SchFT A) (i) : π (vertex M i) = (M.obj i).π :=
  geom_chart M i

private local instance (M : J ⥤ SchFT A) (i) :
    LocallyOfFiniteType (π (vertex M i)) := by
  rw [π_vertex]; infer_instance

public theorem Facts.assemblyStep
    [Tray.U.GrFinite.{0, 0, 0}] [Tray.U.GrLocality.{0, 0, 0, 0, 0}] [QC.CohFinite.{0}] :
    Facts where
  finite M hp m W n := by
    refine (Cell.isHFinite_coh (u M m).cdga.cx.Rsections W (fun j => ?_)).finite n
    have : IsProjective (π (vertex M (W.X j))) := by rw [π_vertex]; exact hp _
    exact PLRingSh.Chart.finite (vertex M (W.X j)) m
  baseChange {A B} _ _ _ {σ} S hl {J} _ {M N} a m W n := by
    have l : Pin.Loc σ := ⟨S, hl⟩
    refine (W.hbc_cohNat (pull a m).cdga.cx.rg l.flat (fun j => ?_)).isBC n
    let i := W.X j
    have := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace (M.obj i).π
    have := quasiSeparatedSpace_of_quasiSeparated (M.obj i).π
    exact loc (vertex M i) (vertex N i) l
      ((toLog (M := M) (X := fam N) a.toNat).app i)
      (by rw [π_vertex, π_vertex]; exact (a.app i).pb)
      (PLRingCoeffs.Chart.congr_app (overCart a).pl i) m

end Deep.SchemeU
end OAI.NumberTheory.Transcendence
